# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Laws.DecodeObligationsGeneralTest do
  @moduledoc """
  What is proven: the checks `AshStrangler.Obligations.decode_verdict/3` and `decode_errors?/1`
  make on a `decode` table, for a table of any length and domains of any length. A table is a
  list of `{legacy, modern}` pairs; a domain is a list or `nil` (no enumerable domain). A value
  may be any term (integers, atoms, text, floats, nested values): the checks compare values with
  `===` and move them around, and every law argument is canonical, so `===` is structural
  equality and no proof looks inside a value. Each law states its answer with helpers written in
  this module (`keys/1`, `mods/1`, `uncovered/2`, `distinct?/1`, `collision_spec/1`) whose
  recursions differ in shape from the checks' own (`Enum.reject`, an accumulating
  `group_by_modern`).

    * `put_get_exact`: `PutGet` holds exactly when the table's modern values are distinct;
      otherwise it reports `{:collisions, groups}`, one group for each modern value that two or
      more entries share, in order of first appearance, with its legacy values in table order.
    * `get_total_exact`: `GetTotal` holds exactly when every legacy domain value is a key of the
      table; otherwise it lists the values that are not, in domain order, repeats kept.
    * `put_total_exact`: the same for the attribute's domain and the table's modern values.
    * `unbounded_domains`: a `nil` legacy domain is `:unbounded` and not an error (it is
      measured against the data by `mix ash_strangler.check`); a `nil` attribute domain is
      `:unbounded` and an error. Stated for a table whose modern values are distinct and the
      other domain the table's own keys or values.
    * `errors_exact`: `decode_errors?/1` is true exactly when a legacy domain value is not a key,
      or the attribute domain is `nil` or holds a value that is not a table value, or the modern
      values are not distinct.

  How it is proved. `postlude_decode_general/DecodeGeneral.lean` encodes a table and the domains
  as Lean lists and proves, by induction on the list, what each translated function computes on
  them: the closure for `in`, `Enum.reject`, `Enum.filter` and `Enum.map` over a list, `covered/2`,
  and `group_by_modern/2` through the invariant that folding a suffix into the groups of a prefix
  gives the groups of the whole table (`grpL xs (seenG P) = seenG (P ++ xs)`). The helpers' own
  translations are related to the same Lean lists, and the five theorems follow from the three
  verdict components and the shape of `decode_errors?/1`.

  Not proven:

    * that an accepted table round-trips through `Lens.decode_lens/2`: `lens_decode_general_test.exs`
      proves the round trip for a table of any length, from hypotheses written with the same
      `keys/1`, `mods/1`, `has?/2` and `distinct?/1` as this module's, not from the verdict itself
      (a group's proof cannot import another group's, josevalim/lynx#92).
    * where the domains come from: `constraint_one_of/1`, `integer_range/2` (and its 256 limit),
      the twin's `one_of`, Ash reflection. Measured by `obligations_test.exs`.
    * that the verifiers pass `decode_verdict/3` the table's `Enum.to_list(entry.values)`, the
      other obligations (`type_agreement`, collapse, coalesce, concat, soft reference, linearity,
      `PutNotNull`), the text of a finding, the SQL assertion, and the wiring from
      `Obligations.errors/1` to a compile error.
  """

  use ExUnit.Case, async: false
  use Lynx.Case

  @tag timeout: :infinity

  alias AshStrangler.Obligations

  laws "decode obligations, any table",
    options: [maxHeartbeats: 8_000_000, maxRecDepth: 200_000] do
    cutoff_impls(Enumerable, except: [List])
    cutoff(&Elixir.Kernel.inspect/1)
    cutoff(&Elixir.Kernel.inspect/2)
    cutoff(&Elixir.Kernel.struct!/2)
    cutoff(Elixir.String.Chars)
    cutoff(Elixir.Inspect)
    cutoff(Elixir.ArgumentError)
    cutoff(Elixir.Range)
    cutoff(Elixir.IO)
    cutoff(Elixir.System)
    cutoff(Elixir.DateTime)
    cutoff(Elixir.NaiveDateTime)
    cutoff(Elixir.Date)
    cutoff(Elixir.Decimal)
    cutoff(Elixir.Ash.Type)
    cutoff(Elixir.Ash.CiString)
    cutoff(AshStrangler.KeyKinds)
    cutoff(Elixir.Calendar)
    cutoff(Elixir.Float)
    cutoff(Elixir.Integer)
    cutoff(&Elixir.Enum.at/2)
    cutoff(&Elixir.Enum.at/3)
    cutoff(&Elixir.Enum.slice/2)
    cutoff(&Elixir.Enum.slice/3)
    cutoff(&Elixir.Enum.take_every/2)
    cutoff(Elixir.Regex)
    cutoff(Elixir.String)
    cutoff(Elixir.Kernel.Utils)
    cutoff(&:erlang.nif_error/1)
    cutoff(AshStrangler.Eval.Unsupported)
    cutoff(Elixir.Enum.EmptyError)
    cutoff(Elixir.Enum.OutOfBoundsError)
    cutoff(Elixir.KeyError)
    cutoff(Elixir.ArithmeticError)
    cutoff(Elixir.FunctionClauseError)
    cutoff(Elixir.MatchError)
    cutoff(Elixir.CaseClauseError)
    cutoff(Elixir.UndefinedFunctionError)
    cutoff(Elixir.RuntimeError)
    cutoff(Elixir.BadMapError)
    cutoff(Elixir.Protocol.UndefinedError)
    cutoff(Elixir.WithClauseError)
    cutoff(Elixir.BadFunctionError)
    cutoff(Elixir.BadArityError)
    cutoff(Elixir.Kernel.TypespecError)
    cutoff(Elixir.ErlangError)
    cutoff(AshStrangler.Info)
    cutoff(AshStrangler.Sql.Printer)
    cutoff(AshStrangler.Expr)
    cutoff(Elixir.Ash.Resource.Info)
    cutoff(Elixir.Spark)

    postlude(["postlude_decode_general"])

    law(put_get_exact(pairs),
      requires: pairs?(pairs),
      ensures:
        case Obligations.decode_verdict(pairs, nil, nil) do
          %{put_get: verdict} ->
            if distinct?(mods(pairs)) do
              verdict === :ok
            else
              verdict === {:collisions, collision_spec(pairs)}
            end
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.ObligationsGen.put_get_law pairs canonical_pairs requires
      """
    )

    law(get_total_exact(pairs, domain),
      requires: pairs?(pairs) and list?(domain),
      ensures:
        case Obligations.decode_verdict(pairs, domain, nil) do
          %{get_total: verdict} ->
            case uncovered(domain, keys(pairs)) do
              [] -> verdict === :ok
              missing -> verdict === {:missing, missing}
            end
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.ObligationsGen.get_total_law pairs domain canonical_pairs canonical_domain requires
      """
    )

    law(put_total_exact(pairs, domain),
      requires: pairs?(pairs) and list?(domain),
      ensures:
        case Obligations.decode_verdict(pairs, nil, domain) do
          %{put_total: verdict} ->
            case uncovered(domain, mods(pairs)) do
              [] -> verdict === :ok
              missing -> verdict === {:missing, missing}
            end
        end,
      proof: ~LEAN"""
      exact Elixir.AshStrangler.ObligationsGen.put_total_law pairs domain canonical_pairs canonical_domain requires
      """
    )

    law(unbounded_domains(pairs),
      requires: pairs?(pairs) and distinct?(mods(pairs)),
      ensures:
        (
          legacy_unbounded = Obligations.decode_verdict(pairs, nil, mods(pairs))
          modern_unbounded = Obligations.decode_verdict(pairs, keys(pairs), nil)

          legacy_unbounded.get_total === :unbounded and
            not Obligations.decode_errors?(legacy_unbounded) and
            modern_unbounded.put_total === :unbounded and
            Obligations.decode_errors?(modern_unbounded)
        ),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.ObligationsGen.unbounded_law pairs canonical_pairs requires
      """
    )

    law(errors_exact(pairs, legacy_domain, modern_domain),
      requires: pairs?(pairs) and domain?(legacy_domain) and domain?(modern_domain),
      ensures:
        Obligations.decode_errors?(
          Obligations.decode_verdict(pairs, legacy_domain, modern_domain)
        ) ===
          errors_spec(pairs, legacy_domain, modern_domain),
      proof: ~LEAN"""
      exact Elixir.AshStrangler.ObligationsGen.errors_law pairs legacy_domain modern_domain canonical_pairs canonical_legacy_domain canonical_modern_domain requires
      """
    )
  end

  defp pairs?([]), do: true
  defp pairs?([{_legacy, _modern} | rest]), do: pairs?(rest)
  defp pairs?(_), do: false

  defp list?([]), do: true
  defp list?([_ | rest]), do: list?(rest)
  defp list?(_), do: false

  defp domain?(nil), do: true
  defp domain?(domain), do: list?(domain)

  defp keys([]), do: []
  defp keys([{legacy, _modern} | rest]), do: [legacy | keys(rest)]

  defp mods([]), do: []
  defp mods([{_legacy, modern} | rest]), do: [modern | mods(rest)]

  defp has?([], _value), do: false
  defp has?([x | rest], value), do: if(x === value, do: true, else: has?(rest, value))

  defp uncovered([], _values), do: []

  defp uncovered([d | rest], values) do
    if has?(values, d), do: uncovered(rest, values), else: [d | uncovered(rest, values)]
  end

  defp distinct?([]), do: true
  defp distinct?([m | rest]), do: if(has?(rest, m), do: false, else: distinct?(rest))

  defp firsts([], _seen), do: []

  defp firsts([m | rest], seen) do
    if has?(seen, m), do: firsts(rest, seen), else: [m | firsts(rest, [m | seen])]
  end

  defp legacies([], _modern), do: []

  defp legacies([{legacy, m} | rest], modern) do
    if m === modern, do: [legacy | legacies(rest, modern)], else: legacies(rest, modern)
  end

  defp groups_for([], _pairs), do: []

  defp groups_for([m | ms], pairs) do
    case legacies(pairs, m) do
      [_single] -> groups_for(ms, pairs)
      group -> [{m, group} | groups_for(ms, pairs)]
    end
  end

  defp collision_spec(pairs), do: groups_for(firsts(mods(pairs), []), pairs)

  defp legacy_gap?(_pairs, nil), do: false

  defp legacy_gap?(pairs, domain) do
    case uncovered(domain, keys(pairs)) do
      [] -> false
      _ -> true
    end
  end

  defp modern_gap?(_pairs, nil), do: true

  defp modern_gap?(pairs, domain) do
    case uncovered(domain, mods(pairs)) do
      [] -> false
      _ -> true
    end
  end

  defp errors_spec(pairs, legacy_domain, modern_domain) do
    if legacy_gap?(pairs, legacy_domain) do
      true
    else
      if modern_gap?(pairs, modern_domain), do: true, else: not distinct?(mods(pairs))
    end
  end
end
