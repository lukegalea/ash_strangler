# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

# Target structs for the `strangler` DSL entities.
#
# Spark builds these from the DSL, so their field names are the option names in
# AshStrangler.Dsl. Kept in one file because they are data with no behaviour;
# splitting them across nine files would be filing, not structure.
#
# Every one of them stores an UNHYDRATED `Ash.Expr` tree -- see
# `AshStrangler.Expr` for why, and `AshStrangler.Lens` for the one place that
# hydrates.

defmodule AshStrangler.Map do
  @moduledoc """
  One attribute projected from legacy data. See `AshStrangler.Dsl`.

  Whether it is writable is **not** a field here. It is computed by
  `AshStrangler.Lens.classify/1` from the shape of `from:`, and `read_only?` is
  an explicit opt-out rather than the declaration of a fact.
  """
  defstruct [
    :attribute,
    :from,
    :zone,
    :because,
    # Required by Spark >= 2.7 so it can attach source annotations to the entity.
    :__spark_metadata__,
    read_only?: false
  ]

  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Decode do
  @moduledoc "A declared bijection between a legacy value set and an attribute value set."
  defstruct [:attribute, :from, :values, :because, :__spark_metadata__, read_only?: false]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Collapse do
  @moduledoc "Several legacy columns collapsed into one attribute by a decision table."
  defstruct [
    :attribute,
    :because,
    :__spark_metadata__,
    hit_policy: :first,
    states: [],
    read_only?: false
  ]

  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Collapse.State do
  @moduledoc "One clause of a `collapse`: a forward guard and a backward assignment."

  # `representation` is the normalised shape from
  # `AshStrangler.Dsl.Combinators.representation/1`: `{:extension, column}`,
  # `{:refuse, reason}` or `{:lossy, to, loss}` — tuples, not keyword lists,
  # so every consumer matches one shape.
  defstruct [:value, :when, :set, :representation, :__spark_metadata__, derived: false]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Coalesce do
  @moduledoc "A legacy NULL read as a default value; the reverse is `NULLIF`."
  defstruct [:attribute, :from, :default, :because, :__spark_metadata__, read_only?: false]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Concat do
  @moduledoc "Several legacy columns joined by a separator; the reverse is `split_part`."
  defstruct [:attribute, :from, :because, :__spark_metadata__, separator: " ", read_only?: false]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Negate do
  @moduledoc "A boolean read inverted. Its own inverse."
  defstruct [:attribute, :from, :because, :__spark_metadata__, read_only?: false]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Affine do
  @moduledoc "A numeric column scaled and shifted: `multiply * col + add`."
  defstruct [
    :attribute,
    :from,
    :because,
    :__spark_metadata__,
    multiply: 1,
    add: 0,
    read_only?: false
  ]

  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Constant do
  @moduledoc "An attribute with no legacy source, given a fixed expression."
  defstruct [:attribute, :expression, :__spark_metadata__]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Unmapped do
  @moduledoc "Attributes deliberately left unmapped, with a stated reason."
  defstruct [:attributes, :because, :__spark_metadata__, as: :null]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Extension do
  @moduledoc """
  Attributes this resource owns outright, stored in the resource's own
  extension table rather than anywhere in the legacy schema.

  See `AshStrangler.Sql.Extension` for the table and
  `AshStrangler.Verifiers.VerifyExtension` for what may be listed here. The
  attributes are their own accounting category: they are not mapped, not
  constant, not unmapped — there is nothing to account *for*, because the
  legacy side has no opinion about them.
  """
  defstruct [:attributes, :__spark_metadata__]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Retired do
  @moduledoc """
  Legacy columns the old application no longer reads, declared so the
  `:read_from_new` reverse view may answer NULL for them.

      retired [:legacy_flag, :sort_hint], because: "Nothing reads these since 2025."

  A declaration about the **twin's** columns, not the resource's attributes: it
  is the way out of `AshStrangler.Verifiers.VerifyReverseMappable`'s refusal of a
  twin column no mapping writes.
  """
  defstruct [:columns, :because, :__spark_metadata__]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Tenant do
  @moduledoc """
  The tenant attribute, derived from legacy data.

      tenant :organization_id, derive: expr(client_party.organization_id)

  The derive expression resolves on the twin through `belongs_to`/`has_one`
  relationships — the same resolution machinery the mapping lenses use — and
  the attribute is read-only by construction: the tenant comes from the legacy
  rows, never from the host write.

  ash_strangler does not configure Ash multitenancy; the host's resource
  declares its own `multitenancy` block if it wants one. What the strangler
  guarantees is the attribute's value — the same row reads the same tenant
  through every path, because there is only one derivation of it.
  """
  defstruct [:attribute, :derive, :allow_unproven, :__spark_metadata__]
  @type t :: %__MODULE__{}
end

defmodule AshStrangler.Key do
  @moduledoc "How the modern primary key is derived from the legacy key."
  defstruct [:attribute, :from, :strategy, :__spark_metadata__]
  @type t :: %__MODULE__{}

  @doc "The legacy key columns, as a list (one element unless the key is composite)."
  @spec columns(t()) :: [atom()]
  def columns(%__MODULE__{from: from}), do: List.wrap(from)

  @doc "True when the key is derived from more than one legacy column."
  @spec composite?(t()) :: boolean()
  def composite?(%__MODULE__{from: from}), do: is_list(from)

  @doc false
  # A one-element list is a single column; a packed strategy's registry is
  # compiled before the resource that names it, so verifiers can read it.
  def transform(%__MODULE__{} = key) do
    key = %{key | from: AshStrangler.Reference.normalize_from(key.from)}

    with {:uuid_v8, registry, _kind} when is_atom(registry) <- key.strategy do
      Code.ensure_compiled(registry)
    end

    {:ok, key}
  end
end

defmodule AshStrangler.Reference do
  @moduledoc """
  An attribute holding another row's packed key, derived from the legacy
  foreign key columns. See the `reference` entity.
  """
  defstruct [:attribute, :kind, :from, :soft, :__spark_metadata__]
  @type t :: %__MODULE__{}

  @doc "The legacy columns, as a list."
  @spec columns(t()) :: [atom()]
  def columns(%__MODULE__{from: from}), do: List.wrap(from)

  @doc false
  def transform(%__MODULE__{kind: {registry, _kind}} = reference) do
    Code.ensure_compiled(registry)
    {:ok, %{reference | from: normalize_from(reference.from)}}
  end

  @doc false
  def normalize_from([single]), do: single
  def normalize_from(from), do: from
end

defmodule AshStrangler.Source do
  @moduledoc """
  The legacy relation a resource is mapped onto — a *twin* module rather than a
  relation name. See `AshStrangler.Twin`.
  """
  defstruct [
    :twin,
    :writes,
    :notify_channel,
    :__spark_metadata__,
    on_update: :full_row,
    backfill_interlock?: false,
    notify?: false,
    ledger?: false,
    ledger_omit: [],
    observers: [],
    mappings: [],
    extensions: [],
    tenants: [],
    retirements: [],
    keys: [],
    # Set by ResolveMappingTarget when a `use AshStrangler.Mapping` fragment
    # supplied this source entity. Persisted on the merged entity because
    # Spark intentionally does not persist a parent's `fragments:` list.
    mapping_target: nil,
    mapping_module: nil,
    mapping_target_unverifiable?: false
  ]

  @type t :: %__MODULE__{}
end
