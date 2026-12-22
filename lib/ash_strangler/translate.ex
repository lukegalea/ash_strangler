# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Translate do
  @moduledoc """
  Filter and sort translation through a forward lens.

  A façade filters and sorts on its own attributes, and the rows come from a
  source resource that has never heard of them. This module rewrites a filter
  or a sort over the façade's attributes into one over the source's, so the
  source's data layer does the work (and the source's policies still decide what
  it may see).

  `lenses` is the map `AshStrangler.Lens.over/3` returns.

  ## Two rewrites

    * **Forward substitution** (always sound). Each façade attribute becomes
      its lens's forward expression over the source: a rename is the source
      attribute, a `decode` is a `CASE`, a `concat` is the concatenation.
    * **Backward rewrite** (an optimisation, taken only when it is exact). A
      comparison of an invertible, single-column lens with a literal (`==`,
      `!=`, `in`) is rewritten to compare the source column with the literal put
      through the lens. `state == :finished` becomes `status == :done` with no
      `CASE`, so the source's index applies. The right side must be a literal
      value: a comparison whose other side is itself an expression — a
      reference to another façade attribute, a call, a list holding either —
      stays whole, and forward substitution translates both sides. It is not
      taken when the put of a literal has no encoding (the forward substitution
      is then the answer), and never for a lens whose reverse is not exact
      (`affine`, a cast, `concat`).

      Three limits keep it exact. It is taken only for a comparison reached
      from the root through `and` and `or`: under `not`, or inside a call, a
      value that is `NULL` through the façade and `false` through the rewrite
      selects different rows, so those subtrees are forward substitution. A
      `decode` is never rewritten for `!=`, because a source row holding a
      value outside the table reads `NULL` through the façade (so
      `state != :finished` is not true of it) while `status != 'done'` is true
      of it. And a `decode` whose table sends two legacy values to one modern
      value is never rewritten, because the put of that value names only one
      legacy value. The rewrite is exact for rows whose source column holds a
      value the lens maps (a `decode` table entry) or `NULL`, and for `==` and
      `in` it selects the same rows for any other value as well.

  ## What is refused

  A reference with a relationship path, `exists/2`, `parent/1`, and any
  expression whose forward direction needs SQL the Ash expression language does
  not have (`fragment`, a time-zone shift, an extension column). The error names
  the node: a filter that cannot be translated must not be silently dropped,
  because that widens the result.

  That list is for the facade's own filter. An `exists/2` inside a lens's
  forward expression is not refused: the expression is handed to the source,
  which evaluates its own relationship, so nothing is dropped. A facade cannot
  hold such a lens in any case: `AshStrangler.Facade.Verifiers.VerifyEvaluable`
  refuses an attribute `AshStrangler.Eval` cannot run.

  Filtering or sorting on a field the viewer may not read is not this
  module's decision: a facade read refuses it before translating
  (`AshStrangler.Facade.Read`), and the translated expression names the
  source column, so the source's own field policies see it there as well.
  """

  alias Ash.Query.Ref
  alias AshStrangler.{Eval, Expr, Lens}
  alias AshStrangler.Translate.Backward

  @comparisons [Ash.Query.Operator.Eq, Ash.Query.Operator.NotEq, Ash.Query.Operator.In]

  # The forward lens calls the source's data layer has no spelling for.
  @no_ash_spelling [
    :strangler_ext,
    :strangler_ext_state,
    :strangler_hold,
    :strangler_touch,
    :strangler_v8,
    :strangler_v8_part,
    :at_zone,
    :fragment
  ]

  @doc """
  Translates a filter expression over the façade's attributes (hydrated against
  the façade, as `query.filter` is) into one over `source`, hydrated against it.
  """
  @spec filter(%{atom() => Lens.t()}, term(), Ash.Resource.t()) ::
          {:ok, term()} | {:error, term()}
  def filter(lenses, %Ash.Filter{expression: expression}, source),
    do: filter(lenses, expression, source)

  def filter(_lenses, nil, _source), do: {:ok, nil}

  def filter(lenses, expression, source) do
    {:ok, translate(lenses, expression, source)}
  catch
    {:untranslatable, reason} -> {:error, {:untranslatable, reason}}
  end

  # The walk keeps to the nodes through which a row is selected by being `true`:
  # `and` and `or`. A comparison reached that way may take the backward rewrite,
  # because the rewrite and the original can differ only between `false` and `NULL`
  # (never `true`), and `and` and `or` do not turn that difference into one in
  # whether the row is selected. Under `not`, as the argument of a call or anywhere
  # else, `false` and `NULL` are different values, so the whole subtree is forward
  # substitution.
  defp translate(
         lenses,
         %Ash.Query.BooleanExpression{op: op, left: left, right: right} = node,
         source
       )
       when op in [:and, :or],
       do: %{
         node
         | left: translate(lenses, left, source),
           right: translate(lenses, right, source)
       }

  defp translate(
         lenses,
         %{__struct__: struct, left: %Ref{relationship_path: []} = ref} = node,
         source
       )
       when struct in @comparisons do
    case rewrite_comparison(lenses, node, ref, source) do
      {:ok, rewritten} -> rewritten
      :error -> substitute(lenses, node, source)
    end
  end

  defp translate(lenses, other, source), do: substitute(lenses, other, source)

  defp substitute(lenses, expression, source) do
    Ash.Filter.map(expression, fn
      %Ref{relationship_path: [_ | _]} = ref ->
        refuse!(ref, "a reference through a relationship")

      %Ref{} = ref ->
        {:halt, forward_expression!(lenses, ref, source)}

      %{__struct__: struct} = node when struct in [Ash.Query.Exists, Ash.Query.Parent] ->
        refuse!(node, inspect(struct))

      other ->
        other
    end)
  end

  @doc """
  Translates a sort over the façade's attributes into one over the source.

  Each `{attribute, direction}` becomes `{source_attribute, direction}` when the
  lens is a rename, and `{expression, direction}` (the forward expression, which
  the source's data layer sorts by) otherwise. A decode therefore sorts by the
  decoded value, which is the order the façade's reader sees.
  """
  @spec sort(%{atom() => Lens.t()}, [{atom() | struct(), atom()}]) ::
          {:ok, [{atom() | term(), atom()}]} | {:error, term()}
  def sort(lenses, sort) do
    case sort_entries(lenses, sort) do
      {:ok, entries} -> {:ok, entries}
      {:error, reason} -> {:error, {:untranslatable, reason}}
    end
  end

  defp sort_entries(_lenses, []), do: {:ok, []}

  defp sort_entries(lenses, [{field, direction} | rest]) do
    with {:ok, lens} <- fetch_lens(lenses, field_name(field)),
         {:ok, entry} <- sort_entry(lens, direction),
         {:ok, entries} <- sort_entries(lenses, rest) do
      {:ok, [entry | entries]}
    end
  end

  defp sort_entry(lens, direction) do
    case Expr.simple_reference(lens.forward) do
      {:ok, column} ->
        {:ok, {column, direction}}

      :error ->
        with {:ok, expression} <- ash_expression(lens.forward), do: {:ok, {expression, direction}}
    end
  end

  # --- forward substitution ---------------------------------------------------

  defp forward_expression!(lenses, %Ref{attribute: attribute}, source) do
    lens = lens!(lenses, field_name(attribute))

    expression =
      case ash_expression(lens.forward) do
        {:ok, expression} -> expression
        {:error, {why, node}} -> refuse!(node, why)
      end

    case Ash.Filter.hydrate_refs(expression, %{resource: source, public?: false}) do
      {:ok, hydrated} ->
        hydrated

      {:error, error} ->
        refuse!(expression, "it does not hydrate against the source: #{inspect(error)}")
    end
  end

  defp lens!(lenses, name) do
    case fetch_lens(lenses, name) do
      {:ok, lens} -> lens
      {:error, {why, node}} -> refuse!(node, why)
    end
  end

  defp fetch_lens(lenses, name) do
    case Map.get(lenses, name) do
      %Lens{forward: forward} = lens when not is_nil(forward) or lens.combinator == :unmapped ->
        {:ok, lens}

      _ ->
        {:error, {"it has no forward lens", name}}
    end
  end

  defp field_name(%{name: name}), do: name
  defp field_name(name) when is_atom(name), do: name

  # --- backward rewrite -------------------------------------------------------

  defp rewrite_comparison(lenses, node, %Ref{attribute: attribute}, source) do
    with %Lens{} = lens <- Map.get(lenses, field_name(attribute)),
         true <- Eval.evaluable?(lens),
         true <- literal?(node.right),
         {:ok, column, values} <- backward(lens, node.__struct__.operator(), node.right),
         {:ok, source_ref} <- source_ref(column, source) do
      {:ok, %{node | left: source_ref, right: values}}
    else
      # Not rewritten: forward substitution replaces the references, on both sides
      # when the right side is itself an expression.
      _ -> :error
    end
  end

  # The backward rewrite compares the source column with a literal value put
  # through the lens. A right side that is itself an expression — a reference
  # to another facade attribute, a call, or a list or MapSet holding either —
  # must not be encoded: a rename's put of a reference returns the reference
  # unchanged, and rewriting then compares the source column with a facade
  # reference it resolves by its own name.
  defp literal?(%MapSet{} = values), do: not Ash.Expr.expr?(MapSet.to_list(values))
  defp literal?(values), do: not Ash.Expr.expr?(values)

  defp backward(lens, operator, %MapSet{} = values) do
    with {:ok, column, encoded} <- Backward.plan(lens, operator, MapSet.to_list(values)),
         do: {:ok, column, MapSet.new(encoded)}
  end

  defp backward(lens, operator, values), do: Backward.plan(lens, operator, values)

  defp source_ref(column, source) do
    Ash.Filter.hydrate_refs(
      %Ref{attribute: column, relationship_path: [], resource: nil},
      %{resource: source, public?: false}
    )
  end

  # --- the Ash expression a lens renders to -----------------------------------

  # The lens expression is a closed node set; the SQL printer renders it, this
  # renders it to plain Ash expression nodes. Only `strangler_case` has no Ash
  # spelling and becomes an `if` chain; a node with no Ash equivalent is refused,
  # the first one met bottom-up and left to right, as `{:error, {why, node}}`.
  @doc false
  @spec ash_expression(term()) :: {:ok, term()} | {:error, {String.t(), term()}}
  def ash_expression(expression) do
    case refusal(expression) do
      nil -> {:ok, Expr.map(expression, &ash_node/1)}
      {why, node} -> {:error, {why, node}}
    end
  end

  # The first node, children before their parent and arguments left to right, that has
  # no Ash spelling.
  defp refusal(%Ash.Query.Call{args: args} = call), do: refusal_of(args) || call_refusal(call)

  defp refusal(%Ash.Query.BooleanExpression{left: left, right: right}),
    do: refusal(left) || refusal(right)

  defp refusal(%Ash.Query.Not{expression: inner}), do: refusal(inner)
  defp refusal(%Ash.Query.Exists{expr: inner}), do: refusal(inner)
  defp refusal(%Ash.CustomExpression{expression: inner}), do: refusal(inner)
  defp refusal(list) when is_list(list), do: refusal_of(list)
  defp refusal({key, value}) when is_atom(key), do: refusal(value)
  defp refusal(_other), do: nil

  defp refusal_of([]), do: nil
  defp refusal_of([node | rest]), do: refusal(node) || refusal_of(rest)

  defp call_refusal(%Ash.Query.Call{name: name} = call) when name in @no_ash_spelling,
    do: {Atom.to_string(name) <> " has no Ash expression", call}

  # A Postgres type name is a plain identifier, so `inspect/1`'s escaping never applies:
  # quoting it is `inspect(type)`.
  defp call_refusal(%Ash.Query.Call{name: :type, args: [_value, type | _]} = call)
       when is_binary(type),
       do: {"a cast to the Postgres type \"" <> type <> "\"", call}

  defp call_refusal(_call), do: nil

  defp ash_node(%Ash.Query.Call{name: :strangler_case, args: [subject, pairs, default]}) do
    otherwise = if default == :none, do: nil, else: default

    pairs
    |> Enum.reverse()
    |> Enum.reduce(otherwise, fn {match, result}, rest ->
      condition = call(:==, [subject, match], true)
      call(:if, [condition, [do: result, else: rest]], false)
    end)
  end

  defp ash_node(other), do: other

  defp call(name, args, operator?),
    do: %Ash.Query.Call{name: name, args: args, operator?: operator?, relationship_path: []}

  defp refuse!(node, why), do: throw({:untranslatable, {why, node}})
end
