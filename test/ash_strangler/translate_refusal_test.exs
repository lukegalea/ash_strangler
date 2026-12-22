# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.TranslateRefusalTest do
  @moduledoc """
  What `Translate` does with a lens's forward expression that the source's data layer has no
  spelling for: `ash_expression/1` and `sort/2` return it as `{:error, {why, node}}` naming the
  first such node (children before their parent, arguments left to right), and rewrite a
  `strangler_case` to the `if` chain.
  """

  use ExUnit.Case, async: true

  alias Ash.Query.{BooleanExpression, Call, Not, Ref}
  alias AshStrangler.{Lens, Translate}

  defp ref(name), do: %Ref{attribute: name, relationship_path: []}

  defp call(name, args, operator? \\ false),
    do: %Call{name: name, args: args, operator?: operator?, relationship_path: []}

  defp lens(forward), do: %Lens{forward: forward, combinator: :rename}

  describe "ash_expression/1" do
    test "refuses each call with no Ash spelling, naming it" do
      for name <-
            ~w(strangler_ext strangler_ext_state strangler_hold strangler_touch strangler_v8 strangler_v8_part at_zone fragment)a do
        node = call(name, [ref(:a)])

        assert {:error, {why, ^node}} = Translate.ash_expression(call(:+, [node, 1], true))
        assert why == "#{name} has no Ash expression"
      end
    end

    test "refuses a cast to a Postgres type, quoting the type" do
      node = call(:type, [ref(:a), "numeric(10,2)"])

      assert {:error, {~s[a cast to the Postgres type "numeric(10,2)"], ^node}} =
               Translate.ash_expression(node)

      assert {:ok, _} = Translate.ash_expression(call(:type, [ref(:a), :integer]))
    end

    test "names the first refused node, bottom-up and left to right" do
      first = call(:fragment, [ref(:a)])
      second = call(:at_zone, [ref(:b), "UTC"])
      outer = call(:strangler_touch, [first, second])

      assert {:error, {_, ^first}} = Translate.ash_expression(outer)

      expression = %BooleanExpression{
        op: :and,
        left: %Not{expression: second},
        right: first
      }

      assert {:error, {_, ^second}} = Translate.ash_expression(expression)
    end

    test "reaches a node below a list, a keyword and a case's pairs" do
      node = call(:fragment, [ref(:a)])

      for expression <- [
            call(:coalesce, [[ref(:b), node]]),
            call(:if, [ref(:c), [do: node, else: 1]]),
            call(:strangler_case, [ref(:s), [{:open, node}], :none])
          ] do
        assert {:error, {_, ^node}} = Translate.ash_expression(expression)
      end
    end

    test "rewrites a strangler_case to an if chain and leaves the rest alone" do
      expression = call(:strangler_case, [ref(:s), [{:a, 1}, {:b, 2}], :none])

      assert {:ok, %Call{name: :if, args: [first, [do: 1, else: second]]}} =
               Translate.ash_expression(expression)

      assert %Call{name: :==, args: [%Ref{attribute: :s}, :a]} = first
      assert %Call{name: :if, args: [_, [do: 2, else: nil]]} = second

      assert {:ok, %Call{name: :if, args: [_, [do: 1, else: :z]]}} =
               Translate.ash_expression(call(:strangler_case, [ref(:s), [{:a, 1}], :z]))

      plain = call(:+, [ref(:a), 1], true)
      assert Translate.ash_expression(plain) == {:ok, plain}
    end
  end

  describe "sort/2" do
    test "a simple reference sorts by its column in any direction" do
      lenses = %{a: lens(ref(:col))}

      for direction <- [:asc, :desc, :asc_nils_first, :desc_nils_last] do
        assert Translate.sort(lenses, [{:a, direction}]) == {:ok, [{:col, direction}]}
      end
    end

    test "refuses the first entry whose forward expression has no Ash spelling" do
      node = call(:fragment, [ref(:a)])

      lenses = %{
        a: lens(call(:+, [ref(:a), 1], true)),
        b: lens(node),
        c: lens(call(:at_zone, []))
      }

      assert {:ok, [{%Call{name: :+}, :asc}]} = Translate.sort(lenses, [{:a, :asc}])

      assert {:error, {:untranslatable, {_, ^node}}} =
               Translate.sort(lenses, [{:a, :asc}, {:b, :desc}, {:c, :asc}])

      assert {:error, {:untranslatable, {"it has no forward lens", :missing}}} =
               Translate.sort(lenses, [{:missing, :asc}, {:b, :asc}])
    end
  end
end
