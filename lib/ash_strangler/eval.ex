# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Eval do
  @moduledoc """
  The BEAM evaluator for a `%AshStrangler.Lens{}`: `get` and `put` over plain
  values, with no database and no twin.

  `AshStrangler.Sql.Printer` renders a lens into SQL for a view or a trigger.
  This module evaluates the **same expression trees** in the BEAM, for a caller
  that holds rows already read (a façade over an Ash resource) and has no
  relation to render SQL against. The two are held to one meaning by a property
  test: for generated rows, the value this module computes equals the value
  PostgreSQL computes from the printed SQL.

  ## SQL semantics, not Elixir semantics

  A value of `nil` is SQL `NULL`. Comparison and arithmetic with `NULL` give
  `NULL`; `and`, `or` and `not` are three-valued; `CASE` takes the `ELSE` when its
  condition is `NULL`; `||` (Ash's null-default) is `coalesce`; `<>` is SQL's
  `||` and propagates `NULL`. An atom compares equal to the string it prints as,
  because that is what the printer's literal does.

  ## `get` and `put`

    * `forward/3` is `get`: the attribute's value from a source row.
    * `put/3` is the reverse: `{:ok, [{column, value}]}` from the attribute values
      being written, or `{:error, {:read_only, because}}` when the lens has no
      reverse. It reads only the incoming attributes; the one exception is a
      `touch()` or a held column, which read the stored row given as `:prior`.

  ## Tiers

  Tier 1 is the single-source combinators: `map` (rename, derived cast, `zone:`),
  `decode`, `negate`, `affine`, `coalesce`, `constant` and `unmapped`. Tier 2 adds
  `concat`, `collapse` over source-attribute guards, and `reference`.
  `evaluable?/1` is the boundary: a `fragment` (other than the `split_part` a
  `concat` writes), an extension column, a join, an `exists`, or a call this
  module has no clause for is refused with `AshStrangler.Eval.Unsupported`,
  naming the node.

  ## Forbidden fields

  A source value that is an `Ash.ForbiddenField` makes the result a
  `%Ash.ForbiddenField{}` named for the lens's attribute, and nothing is
  computed from it. A reader without the source column's grant therefore sees a
  forbidden field through the lens, never the value, and never a value derived
  from it.
  """

  alias Ash.Query.{BooleanExpression, Call, Exists, Not, Parent, Ref}
  alias AshStrangler.{Expr, Lens}

  defmodule Unsupported do
    @moduledoc "Raised for an expression outside the evaluable tiers."
    defexception [:message]
  end

  # The calls `eval/2` runs. It refuses one `runs/2` is false for, and
  # `unevaluable/1` lists it, so the two cannot disagree.
  @no_arguments [:now, :today]
  @one_argument [:not, :-, :is_nil, :abs, :round, :ceil, :floor] ++
                  [:string_downcase, :string_upcase, :string_trim, :string_length]
  @two_arguments [:==, :!=, :>, :>=, :<, :<=, :+, :-, :*, :/, :<>, :||, :and, :or] ++
                   [:strangler_hold, :strangler_touch]
  @any_arguments [:least, :greatest]

  # The Postgres type names a value is cast to, each also as an array.
  @text_types ["text", "varchar", "character varying"]
  @integer_types ["integer", "int4", "bigint", "int8", "smallint"]
  @decimal_types ["numeric", "decimal"]
  @float_types ["double precision", "float8", "real"]
  @postgres_types for type <-
                        @text_types ++
                          @integer_types ++
                          @decimal_types ++ @float_types ++ ["citext", "boolean", "uuid"],
                      suffix <- ["", "[]"],
                      do: type <> suffix

  defguardp runs(name, args)
            when (name in @no_arguments and args == []) or
                   (name in @one_argument and length(args) == 1) or
                   (name in @two_arguments and length(args) == 2) or
                   name in @any_arguments or
                   (name in [:strangler_case, :strangler_v8] and length(args) == 3) or
                   (name == :strangler_v8_part and length(args) == 4) or
                   (name in [:if, :in] and length(args) == 2 and is_list(hd(tl(args)))) or
                   (name == :at_zone and length(args) == 2 and is_binary(hd(tl(args)))) or
                   (name == :type and length(args) >= 2 and
                      (not is_binary(hd(tl(args))) or hd(tl(args)) in @postgres_types)) or
                   (name == :fragment and length(args) == 4 and
                      hd(args) == "split_part(?, ?, ?)")

  @doc """
  The value of `lens`'s attribute from `row`, a map keyed by source attribute.

  Options: `:now` (a `DateTime`, for `now()`).
  """
  @spec forward(Lens.t(), map(), keyword()) :: term()
  def forward(%Lens{forward: nil, combinator: :unmapped}, _row, _opts), do: nil

  def forward(%Lens{forward: nil}, _row, _opts),
    do: unsupported!("a key lens, which has no expression,")

  def forward(%Lens{} = lens, row, opts) do
    case Enum.find_value(lens.sources, &forbidden(row, &1)) do
      nil ->
        eval(lens.forward, context(opts, fn ref -> fetch!(row, ref) end))

      %Ash.ForbiddenField{} ->
        # Fresh, never the source's struct: it can carry `original_value`.
        %Ash.ForbiddenField{field: lens.attribute, type: :attribute}
    end
  end

  def forward(lens, row), do: forward(lens, row, [])

  @doc """
  The legacy columns a write of `attributes` stores, through `lens`.

  `attributes` maps attribute names to the incoming values. Options: `:now`, and
  `:prior` (`%{attributes: %{}, columns: %{}}`, the stored row an update starts
  from; without it the write is an insert).
  """
  @spec put(Lens.t(), map(), keyword()) ::
          {:ok, [{atom(), term()}]} | {:error, {:read_only, String.t() | nil}}
  def put(%Lens{writes: []} = lens, _attributes, _opts), do: {:error, {:read_only, lens.because}}

  def put(%Lens{writes: writes}, attributes, opts) do
    ctx =
      opts
      |> context(fn ref -> fetch!(attributes, ref) end)
      |> Map.put(:prior, Keyword.get(opts, :prior))

    {:ok, Enum.map(writes, fn {column, expression} -> {column, eval(expression, ctx)} end)}
  end

  def put(lens, attributes), do: put(lens, attributes, [])

  @doc """
  True when `lens` can be evaluated here, in both directions: it holds no node
  outside the evaluable set.
  """
  @spec evaluable?(Lens.t()) :: boolean()
  def evaluable?(%Lens{} = lens), do: unevaluable(lens) == []

  @doc """
  What keeps `lens` from being evaluated here: one description per node outside
  the evaluable set, in the order met, or `[]` when `evaluable?/1`.
  """
  @spec unevaluable(Lens.t()) :: [String.t()]
  def unevaluable(%Lens{} = lens), do: for({_kind, what} <- findings(lens), do: what)

  @doc false
  # `unevaluable/1` without the calls, for a caller that evaluates state by state and skips
  # only the ones that reach a call this module cannot run.
  @spec unevaluable_apart_from_calls(Lens.t()) :: [String.t()]
  def unevaluable_apart_from_calls(%Lens{} = lens),
    do: for({:node, what} <- findings(lens), do: what)

  defp findings(%Lens{forward: forward, writes: writes, combinator: combinator}) do
    own =
      case combinator do
        :extension -> [node: "an extension lens, which has no expression here"]
        :tenant -> [node: "a tenant lens, which has no expression here"]
        :opaque -> [node: "an expression holding a fragment"]
        _ -> []
      end

    Enum.flat_map([forward | Enum.map(writes, &elem(&1, 1))], &tree_findings/1) ++ own
  end

  defp tree_findings(expression) when is_map(expression) and not is_struct(expression),
    do: Enum.flat_map(Map.values(expression), &tree_findings/1)

  defp tree_findings(expression) do
    expression
    |> Expr.reduce([], fn
      %Call{name: name}, found when name in [:strangler_ext, :strangler_ext_state] ->
        [{:node, "an extension column (#{name})"} | found]

      %Call{name: name, args: args}, found when runs(name, args) ->
        found

      %Call{name: :fragment, args: args}, found ->
        [{:node, "the fragment " <> inspect(List.first(args))} | found]

      %Call{name: name, args: args}, found ->
        [{:call, "the call #{name}/#{length(args)}"} | found]

      %Exists{}, found ->
        [{:node, "exists(...)"} | found]

      %Parent{}, found ->
        [{:call, "parent(...)"} | found]

      # A function `expr/1` builds as itself rather than as a call, `a[:b]` for one.
      %{__predicate__?: _, name: name, arguments: args}, found ->
        [{:call, "the call #{name}/#{length(args)}"} | found]

      %Ref{relationship_path: [_ | _] = path, attribute: attribute}, found ->
        reference = inspect(Enum.join(path ++ [field_name(attribute)], "."))
        [{:node, "the reference #{reference} crosses a join"} | found]

      _node, found ->
        found
    end)
    |> Enum.reverse()
  end

  defp field_name(%{name: name}), do: name
  defp field_name(name), do: name

  # --- context -----------------------------------------------------------------

  defp context(opts, ref) do
    %{ref: ref, now: Keyword.get_lazy(opts, :now, &DateTime.utc_now/0), prior: nil}
  end

  defp fetch!(source, {[], name}) do
    case Map.fetch(source, name) do
      {:ok, %Ash.NotLoaded{}} -> raise ArgumentError, "#{inspect(name)} is not loaded"
      {:ok, value} -> value
      :error -> raise ArgumentError, "no value for #{inspect(name)}"
    end
  end

  defp fetch!(_source, {path, name}),
    do: unsupported!("the reference #{inspect(Enum.join(path ++ [name], "."))} crosses a join")

  defp forbidden(row, {[], name}) do
    case Map.get(row, name) do
      %Ash.ForbiddenField{} = forbidden -> forbidden
      _ -> nil
    end
  end

  defp forbidden(_row, _source), do: nil

  # --- references and literals ---------------------------------------------------

  defp eval(%Ref{relationship_path: path, attribute: attribute}, ctx) when is_atom(attribute),
    do: ctx.ref.({path, attribute})

  defp eval(%Ref{relationship_path: path, attribute: %{name: name}}, ctx),
    do: ctx.ref.({path, name})

  defp eval(%Ash.CustomExpression{expression: inner}, ctx), do: eval(inner, ctx)

  defp eval(%BooleanExpression{op: :and, left: left, right: right}, ctx),
    do: and3(eval(left, ctx), fn -> eval(right, ctx) end)

  defp eval(%BooleanExpression{op: :or, left: left, right: right}, ctx),
    do: or3(eval(left, ctx), fn -> eval(right, ctx) end)

  defp eval(%Not{expression: inner}, ctx), do: not3(eval(inner, ctx))

  defp eval(%Exists{}, _ctx), do: unsupported!("exists(...)")
  defp eval(%Parent{}, _ctx), do: unsupported!("parent(...)")

  defp eval(%{__predicate__?: _, name: name, arguments: args}, _ctx),
    do: unsupported!("#{name}/#{length(args)}")

  # --- calls -------------------------------------------------------------------

  defp eval(%Call{name: :fragment, args: [template | _] = args}, _ctx)
       when not runs(:fragment, args),
       do: unsupported!("fragment(#{inspect(template)})")

  defp eval(%Call{name: name, args: args}, _ctx) when not runs(name, args),
    do: unsupported!("#{name}/#{length(args)}")

  # --- operators ---------------------------------------------------------------

  defp eval(%Call{name: :==, args: [left, nil]}, ctx), do: is_nil(eval(left, ctx))
  defp eval(%Call{name: :==, args: [nil, right]}, ctx), do: is_nil(eval(right, ctx))
  defp eval(%Call{name: :!=, args: [left, nil]}, ctx), do: not is_nil(eval(left, ctx))
  defp eval(%Call{name: :!=, args: [nil, right]}, ctx), do: not is_nil(eval(right, ctx))

  defp eval(%Call{name: :<>, args: [left, right]}, ctx) do
    with left when not is_nil(left) <- eval(left, ctx),
         right when not is_nil(right) <- eval(right, ctx) do
      text(left) <> text(right)
    end
  end

  defp eval(%Call{name: :||, args: [left, right]}, ctx) do
    case eval(left, ctx) do
      nil -> eval(right, ctx)
      value -> value
    end
  end

  defp eval(%Call{name: :not, args: [arg]}, ctx), do: not3(eval(arg, ctx))
  defp eval(%Call{name: :and, args: [l, r]}, ctx), do: and3(eval(l, ctx), fn -> eval(r, ctx) end)
  defp eval(%Call{name: :or, args: [l, r]}, ctx), do: or3(eval(l, ctx), fn -> eval(r, ctx) end)
  defp eval(%Call{name: :-, args: [arg]}, ctx), do: arithmetic(:-, 0, eval(arg, ctx))

  defp eval(%Call{name: :in, args: [left, values]}, ctx) when is_list(values) do
    case eval(left, ctx) do
      nil ->
        nil

      value ->
        results = Enum.map(values, &compare(:==, value, eval(&1, ctx)))

        cond do
          Enum.any?(results, &(&1 == true)) -> true
          Enum.any?(results, &is_nil/1) -> nil
          true -> false
        end
    end
  end

  defp eval(%Call{name: name, args: [left, right]}, ctx)
       when name in [:==, :!=, :>, :>=, :<, :<=],
       do: compare(name, eval(left, ctx), eval(right, ctx))

  defp eval(%Call{name: name, args: [left, right]}, ctx) when name in [:+, :-, :*, :/],
    do: arithmetic(name, eval(left, ctx), eval(right, ctx))

  # --- functions ---------------------------------------------------------------

  defp eval(%Call{name: :is_nil, args: [arg]}, ctx), do: is_nil(eval(arg, ctx))

  defp eval(%Call{name: :if, args: [condition, branches]}, ctx) when is_list(branches) do
    if eval(condition, ctx) == true do
      eval(Keyword.get(branches, :do), ctx)
    else
      eval(Keyword.get(branches, :else), ctx)
    end
  end

  defp eval(%Call{name: :strangler_case, args: [subject, pairs, default]}, ctx) do
    subject = eval(subject, ctx)

    Enum.find_value(pairs, :no_match, fn {match, result} ->
      if compare(:==, subject, eval(match, ctx)) == true, do: {:match, result}
    end)
    |> case do
      {:match, result} -> eval(result, ctx)
      :no_match when default == :none -> nil
      :no_match -> eval(default, ctx)
    end
  end

  defp eval(%Call{name: :strangler_hold, args: [column, fallback]}, ctx) do
    case ctx.prior do
      nil -> eval(fallback, ctx)
      %{columns: columns} -> stored(columns, column)
    end
  end

  defp eval(%Call{name: :strangler_touch, args: [column, attribute]}, ctx) do
    case ctx.prior do
      nil ->
        ctx.now

      %{attributes: attributes, columns: columns} ->
        if distinct?(Map.get(attributes, attribute), ctx.ref.({[], attribute})),
          do: ctx.now,
          else: stored(columns, column)
    end
  end

  defp eval(%Call{name: :strangler_v8, args: [registry, kind, parts]}, ctx) do
    AshStrangler.KeyKinds.encode(registry, kind, Enum.map(parts, &eval(&1, ctx)))
  end

  defp eval(%Call{name: :strangler_v8_part, args: [registry, kind, index, uuid]}, ctx) do
    case eval(uuid, ctx) do
      nil ->
        nil

      uuid ->
        {:ok, parts} = AshStrangler.KeyKinds.decode(registry, kind, uuid)
        Enum.at(parts, index)
    end
  end

  defp eval(%Call{name: :type, args: [value, type | _rest]}, ctx),
    do: cast(eval(value, ctx), type)

  defp eval(%Call{name: :at_zone, args: [value, zone]}, ctx), do: at_zone(eval(value, ctx), zone)

  defp eval(
         %Call{name: :fragment, args: ["split_part(?, ?, ?)", string, separator, position]},
         ctx
       ) do
    with string when not is_nil(string) <- eval(string, ctx),
         separator when not is_nil(separator) <- eval(separator, ctx),
         position when not is_nil(position) <- eval(position, ctx) do
      split_part(text(string), text(separator), position)
    end
  end

  defp eval(%Call{name: :now, args: []}, ctx), do: ctx.now
  defp eval(%Call{name: :today, args: []}, ctx), do: DateTime.to_date(ctx.now)

  defp eval(%Call{name: name, args: args}, ctx)
       when name in [
              :string_downcase,
              :string_upcase,
              :string_trim,
              :string_length,
              :abs,
              :round,
              :ceil,
              :floor,
              :least,
              :greatest
            ] do
    function(name, Enum.map(args, &eval(&1, ctx)))
  end

  defp eval(literal, _ctx), do: literal

  # --- three-valued logic ------------------------------------------------------

  defp not3(nil), do: nil
  defp not3(value), do: not value

  defp and3(false, _right), do: false

  defp and3(left, right) do
    case {left, right.()} do
      {_, false} -> false
      {true, true} -> true
      _ -> nil
    end
  end

  defp or3(true, _right), do: true

  defp or3(left, right) do
    case {left, right.()} do
      {_, true} -> true
      {false, false} -> false
      _ -> nil
    end
  end

  # --- values ------------------------------------------------------------------

  # Atoms print as the string they name, so they compare as that string. A
  # `CiString` compares case-insensitively, as `citext` does.
  defp normalize(value) when is_atom(value) and value not in [nil, true, false],
    do: Atom.to_string(value)

  defp normalize(%Ash.CiString{} = value), do: Ash.CiString.to_comparable_string(value)
  defp normalize(value), do: value

  defp text(%Ash.CiString{} = value), do: Ash.CiString.value(value)
  defp text(value) when is_atom(value), do: Atom.to_string(value)
  defp text(value) when is_binary(value), do: value
  defp text(value), do: to_string(value)

  defp compare(_op, nil, _right), do: nil
  defp compare(_op, _left, nil), do: nil

  defp compare(op, left, right) do
    left = normalize(left)
    right = normalize(right)
    order = order(left, right)

    case op do
      :== -> order == :eq
      :!= -> order != :eq
      :> -> order == :gt
      :>= -> order in [:gt, :eq]
      :< -> order == :lt
      :<= -> order in [:lt, :eq]
    end
  end

  defp order(%Decimal{} = l, r), do: Decimal.compare(l, decimal(r)) |> decimal_order()
  defp order(l, %Decimal{} = r), do: Decimal.compare(decimal(l), r) |> decimal_order()
  defp order(%DateTime{} = l, %DateTime{} = r), do: DateTime.compare(l, r)
  defp order(%NaiveDateTime{} = l, %NaiveDateTime{} = r), do: NaiveDateTime.compare(l, r)
  defp order(%Date{} = l, %Date{} = r), do: Date.compare(l, r)
  defp order(l, r) when l == r, do: :eq
  defp order(l, r) when l < r, do: :lt
  defp order(_l, _r), do: :gt

  defp decimal_order(:eq), do: :eq
  defp decimal_order(:lt), do: :lt
  defp decimal_order(:gt), do: :gt

  defp decimal(%Decimal{} = value), do: value
  defp decimal(value) when is_integer(value), do: Decimal.new(value)
  defp decimal(value) when is_float(value), do: Decimal.from_float(value)

  # Attribute names are atoms or strings, and `column` is the legacy string. Convert without
  # `to_string/1`: it reaches `String.Chars` and its every implementation, which a proof
  # about a column should never have to model.
  # The stored value of `column`: the first column of the row whose name, as a string, is
  # `column`, whatever its value (`false` and `nil` included), and `nil` when the row has none.
  defp stored(columns, column), do: stored_in(Map.to_list(columns), column)

  defp stored_in([], _column), do: nil

  defp stored_in([{name, value} | rest], column) do
    if column_name(name) == column, do: value, else: stored_in(rest, column)
  end

  defp column_name(name) when is_atom(name), do: Atom.to_string(name)
  defp column_name(name) when is_binary(name), do: name

  defp distinct?(left, right),
    do: if(is_nil(left) and is_nil(right), do: false, else: left != right)

  defp arithmetic(_op, nil, _right), do: nil
  defp arithmetic(_op, _left, nil), do: nil

  defp arithmetic(op, left, right) when is_struct(left, Decimal) or is_struct(right, Decimal) do
    left = decimal(left)
    right = decimal(right)

    case op do
      :+ -> Decimal.add(left, right)
      :- -> Decimal.sub(left, right)
      :* -> Decimal.mult(left, right)
      :/ -> Decimal.div(left, right)
    end
  end

  # SQL's `integer / integer` truncates toward zero, as `div/2` does.
  defp arithmetic(:/, left, right) when is_integer(left) and is_integer(right),
    do: div(left, right)

  defp arithmetic(:/, left, right), do: left / right
  defp arithmetic(:+, left, right), do: left + right
  defp arithmetic(:-, left, right), do: left - right
  defp arithmetic(:*, left, right), do: left * right

  # The casts a lens derives. An Ash type is cast as Ash would; a Postgres type
  # name is a small closed table, because the evaluator will not guess at one it
  # does not know.
  defp cast(nil, _type), do: nil

  defp cast(value, type) when is_binary(type) do
    case String.replace_suffix(type, "[]", "") do
      t when t in @text_types -> text(value)
      "citext" -> Ash.CiString.new(text(value))
      t when t in @integer_types -> to_integer(value)
      t when t in @decimal_types -> decimal(value)
      t when t in @float_types -> to_float(value)
      "boolean" -> value
      "uuid" -> text(value)
    end
  end

  defp cast(value, type) do
    case Ash.Type.cast_input(Ash.Type.get_type(type), value, []) do
      {:ok, cast} -> cast
      _ -> unsupported!("a cast of #{inspect(value)} to #{inspect(type)}")
    end
  end

  defp to_integer(value) when is_integer(value), do: value
  defp to_integer(value) when is_float(value), do: round(value)
  defp to_integer(%Decimal{} = value), do: value |> Decimal.round() |> Decimal.to_integer()
  defp to_integer(value), do: value |> text() |> String.to_integer()

  defp to_float(value) when is_float(value), do: value
  defp to_float(value) when is_integer(value), do: value * 1.0
  defp to_float(%Decimal{} = value), do: Decimal.to_float(value)

  # `timestamp AT TIME ZONE z` is the instant that wall-clock time is in `z`;
  # `timestamptz AT TIME ZONE z` is the wall-clock time `z` shows for the instant.
  defp at_zone(nil, _zone), do: nil

  defp at_zone(value, zone) do
    if String.upcase(zone) in ["UTC", "ETC/UTC"],
      do: shift_to_utc(value),
      else: shift_to_zone(value, zone)
  end

  defp shift_to_utc(%NaiveDateTime{} = naive), do: DateTime.from_naive!(naive, "Etc/UTC")

  defp shift_to_utc(%DateTime{} = instant),
    do: instant |> DateTime.shift_zone!("Etc/UTC") |> DateTime.to_naive()

  defp shift_to_zone(%NaiveDateTime{} = naive, zone) do
    case DateTime.from_naive(naive, zone) do
      {:ok, instant} ->
        instant

      _ ->
        unsupported!(
          "the time zone #{inspect(zone)} (no time zone database, or an ambiguous time)"
        )
    end
  end

  defp shift_to_zone(%DateTime{} = instant, zone) do
    case DateTime.shift_zone(instant, zone) do
      {:ok, shifted} -> DateTime.to_naive(shifted)
      _ -> unsupported!("the time zone #{inspect(zone)} (no time zone database)")
    end
  end

  # PostgreSQL's `split_part`: 1-based, `''` past the last part.
  defp split_part(string, separator, position) when position > 0 do
    string |> String.split(separator) |> Enum.at(position - 1, "")
  end

  defp function(name, args) do
    if name not in [:least, :greatest] and Enum.any?(args, &is_nil/1) do
      nil
    else
      apply_function(name, args)
    end
  end

  defp apply_function(:string_downcase, [v]), do: v |> text() |> String.downcase(:ascii)
  defp apply_function(:string_upcase, [v]), do: v |> text() |> String.upcase(:ascii)
  defp apply_function(:string_trim, [v]), do: v |> text() |> String.trim(" ")
  defp apply_function(:string_length, [v]), do: v |> text() |> String.length()
  defp apply_function(:abs, [v]), do: if(is_struct(v, Decimal), do: Decimal.abs(v), else: abs(v))
  defp apply_function(:round, [v]), do: to_integer(v)
  defp apply_function(:ceil, [v]), do: Float.ceil(v * 1.0) |> trunc()
  defp apply_function(:floor, [v]), do: Float.floor(v * 1.0) |> trunc()
  defp apply_function(:least, args), do: args |> Enum.reject(&is_nil/1) |> extreme(:lt)
  defp apply_function(:greatest, args), do: args |> Enum.reject(&is_nil/1) |> extreme(:gt)

  defp extreme([], _direction), do: nil

  defp extreme(values, direction),
    do:
      Enum.reduce(values, fn value, best ->
        if order(value, best) == direction, do: value, else: best
      end)

  defp unsupported!(what),
    do: raise(Unsupported, "#{what} is outside the expressions AshStrangler.Eval evaluates")
end
