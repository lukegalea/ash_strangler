# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Estate.Obligation do
  @moduledoc """
  One estate obligation: a statement about the legacy rows that no schema can
  prove, a query that measures it and the denominator it is measured over.

  `shape` says what the query returns:

    * `:census`: one row of two integers, `violations` then `total`;
    * `:count`: one row of one integer, the number of violations;
    * `:rows`: the offending rows themselves (none, or a single `0`, is clean).

  `severity` is what a violation means: `:error` fails the report, `:warning`
  only reports. A host brings its own through
  `c:AshStrangler.Estate.Plugin.obligations/1`; `AshStrangler.Estate.Obligations`
  collects the library's own from the estate's resources.

  `category` groups a finding by what kind of problem it names:

    * `:value` — a stored value the mapping cannot read: an undecodable code, a
      value that will not cast, a value outside its vocabulary;
    * `:identity` — two rows the new model cannot tell apart: a duplicate under
      an identity, a shared key namespace;
    * `:reconciliation` — two copies of one row that disagree;
    * `:other` — everything else.
  """

  @enforce_keys [:id, :summary, :denominator, :sql]
  defstruct [
    :id,
    :summary,
    :denominator,
    :sql,
    shape: :census,
    severity: :error,
    source: nil,
    category: :other
  ]

  @type category :: :value | :identity | :reconciliation | :other

  @type t :: %__MODULE__{
          id: String.t(),
          summary: String.t(),
          denominator: String.t(),
          sql: String.t(),
          shape: :census | :count | :rows,
          severity: :error | :warning,
          source: String.t() | nil,
          category: category()
        }
end
