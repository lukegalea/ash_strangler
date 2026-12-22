# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.TranslateFilterWalkTest do
  @moduledoc """
  `Translate.filter_with/4`'s own walk against what it replaced: `Ash.Filter.map/2` with a
  throwing callback. On every filter over the nodes a hydrated filter holds, both give the same
  tree or the same first refusal. What differs, on purpose, is a struct the walk does not know:
  `Ash.Filter.map/2` walked its fields; the walk refuses it, naming it.
  """

  use ExUnit.Case, async: true
  use ExUnitProperties

  alias Ash.Query.{BooleanExpression, Call, Exists, Not, Parent, Ref}
  alias Ash.Query.Function.Contains
  alias Ash.Query.Operator.{Eq, GreaterThan, In, NotEq}
  alias AshStrangler.{Lens, Translate}

  # --- the walk it replaced ---------------------------------------------------

  @comparisons [Eq, NotEq, In]

  defp old_filter(lenses, expression) do
    {:ok, old_translate(lenses, expression)}
  catch
    {:untranslatable, reason} -> {:error, {:untranslatable, reason}}
  end

  defp old_translate(lenses, %BooleanExpression{op: op, left: l, right: r} = node)
       when op in [:and, :or],
       do: %{node | left: old_translate(lenses, l), right: old_translate(lenses, r)}

  defp old_translate(lenses, %{__struct__: s, left: %Ref{relationship_path: []}} = node)
       when s in @comparisons,
       do: old_substitute(lenses, node)

  defp old_translate(lenses, other), do: old_substitute(lenses, other)

  defp old_substitute(lenses, expression) do
    Ash.Filter.map(expression, fn
      %Ref{relationship_path: [_ | _]} = ref ->
        throw({:untranslatable, {"a reference through a relationship", ref}})

      %Ref{attribute: attribute} ->
        {:halt, old_forward(lenses, attribute)}

      %{__struct__: s} = node when s in [Exists, Parent] ->
        throw({:untranslatable, {inspect(s), node}})

      other ->
        other
    end)
  end

  defp old_forward(lenses, attribute) do
    with {:ok, lens} <- fetch(lenses, attribute),
         {:ok, expression} <- Translate.ash_expression(lens.forward) do
      expression
    else
      {:error, {why, node}} -> throw({:untranslatable, {why, node}})
    end
  end

  defp fetch(lenses, name) do
    case Map.get(lenses, name) do
      %Lens{forward: forward} when not is_nil(forward) -> {:ok, Map.fetch!(lenses, name)}
      _ -> {:error, {"it has no forward lens", name}}
    end
  end

  # --- generators -------------------------------------------------------------

  defp lenses do
    %{
      a: %Lens{forward: %Ref{attribute: :col_a, relationship_path: []}, combinator: :rename},
      b: %Lens{
        forward: %Call{
          name: :strangler_case,
          args: [%Ref{attribute: :col_b, relationship_path: []}, [{1, :one}, {2, :two}], :none],
          relationship_path: [],
          operator?: false
        },
        combinator: :decode
      },
      c: %Lens{
        forward: %Call{
          name: :fragment,
          args: ["upper(?)", %Ref{attribute: :col_c, relationship_path: []}],
          relationship_path: [],
          operator?: false
        },
        combinator: :opaque
      },
      d: %Lens{forward: nil, combinator: :key}
    }
  end

  defp facade_ref,
    do: map(member_of([:a, :b, :c, :d, :missing]), &%Ref{attribute: &1, relationship_path: []})

  defp literal do
    one_of([
      integer(-3..3),
      member_of([:open, :done, nil, true, false, "text"]),
      constant(~U[2026-01-01 00:00:00Z]),
      constant(Decimal.new("1.5")),
      constant(Ash.CiString.new("Hi"))
    ])
  end

  defp leaf do
    one_of([
      facade_ref(),
      literal(),
      constant(%Ref{attribute: :a, relationship_path: [:rel]}),
      constant(%Exists{path: [:rel], expr: %Ref{attribute: :a, relationship_path: []}}),
      constant(%Parent{expr: %Ref{attribute: :a, relationship_path: []}})
    ])
  end

  defp tree(depth) when depth <= 0, do: leaf()

  defp tree(depth) do
    inner = tree(depth - 1)

    one_of([
      leaf(),
      map({member_of([:and, :or]), inner, inner}, fn {op, l, r} ->
        %BooleanExpression{op: op, left: l, right: r}
      end),
      map(inner, &%Not{expression: &1}),
      map({member_of([Eq, NotEq, GreaterThan, In]), inner, inner}, fn {m, l, r} ->
        struct(m, left: l, right: r)
      end),
      map(list_of(inner, max_length: 3), &%Call{name: :f, args: &1, relationship_path: []}),
      map({inner, inner}, fn {a, b} -> %Contains{arguments: [a, {:key, b}]} end),
      map(inner, &%Ash.CustomExpression{expression: &1, simple_expression: &1}),
      map(list_of(inner, max_length: 3), &MapSet.new/1),
      map({inner, inner}, fn {a, b} -> [a, {:k, b}] end)
    ])
  end

  defp hydrate(expression), do: {:ok, expression}
  defp decline(_lenses, _node, _ref), do: :error

  # --- properties -------------------------------------------------------------

  property "the walk is Ash.Filter.map's walk with the refusals returned" do
    check all(filter <- tree(3), max_runs: 400) do
      assert Translate.filter_with(lenses(), filter, &hydrate/1, &decline/3) ==
               old_filter(lenses(), filter)
    end
  end

  property "the rewrite is asked about a comparison only when its right side is a literal" do
    check all(filter <- tree(3), max_runs: 400) do
      test = self()

      Translate.filter_with(
        lenses(),
        filter,
        &hydrate/1,
        fn _lenses, node, _ref ->
          send(test, {:asked, node.right})
          :error
        end
      )

      asked = drain([])
      assert Enum.all?(asked, &(not Ash.Expr.expr?(as_list(&1))))
    end
  end

  defp as_list(%MapSet{} = set), do: MapSet.to_list(set)
  defp as_list(other), do: other

  defp drain(acc) do
    receive do
      {:asked, right} -> drain([right | acc])
    after
      0 -> acc
    end
  end

  # --- what differs, on purpose -------------------------------------------------

  describe "a struct the walk does not know" do
    test "is refused, naming it, wherever it stands" do
      unknown = %URI{host: "example.test"}

      filter = %Not{
        expression: %Eq{left: %Ref{attribute: :a, relationship_path: []}, right: unknown}
      }

      assert {:error, {:untranslatable, {"a filter node it does not walk", ^unknown}}} =
               Translate.filter_with(lenses(), filter, &hydrate/1, &decline/3)
    end

    test "a plain value struct is not" do
      value = ~D[2026-01-01]
      filter = %Eq{left: %Ref{attribute: :a, relationship_path: []}, right: value}

      assert {:ok, %Eq{right: ^value}} =
               Translate.filter_with(lenses(), filter, &hydrate/1, &decline/3)
    end
  end

  test "a literal that is a plain value is handed to the rewrite, an expression is not" do
    test = self()

    ask = fn _lenses, node, _ref ->
      send(test, {:asked, node.right})
      :error
    end

    ref = %Ref{attribute: :a, relationship_path: []}

    Translate.filter_with(lenses(), %Eq{left: ref, right: 1}, &hydrate/1, ask)
    Translate.filter_with(lenses(), %In{left: ref, right: MapSet.new([1, 2])}, &hydrate/1, ask)
    Translate.filter_with(lenses(), %Eq{left: ref, right: ref}, &hydrate/1, ask)

    Translate.filter_with(
      lenses(),
      %Eq{left: ref, right: %Call{name: :f, args: [1]}},
      &hydrate/1,
      ask
    )

    assert Enum.sort(drain([])) == [1, MapSet.new([1, 2])] |> Enum.sort()
  end
end
