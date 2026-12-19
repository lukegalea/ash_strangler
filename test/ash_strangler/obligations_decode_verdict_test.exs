# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.ObligationsDecodeVerdictTest do
  use ExUnit.Case, async: true

  alias AshStrangler.Obligations

  @table [open: :new, done: :finished, cancelled: :dropped]

  describe "decode_verdict/3" do
    test "a table that covers both domains and inverts is accepted" do
      verdict = Obligations.decode_verdict(@table, [:open, :done], [:new, :finished])

      assert verdict == %{get_total: :ok, put_total: :ok, put_get: :ok}
      refute Obligations.decode_errors?(verdict)
    end

    test "the legacy values the table lacks, in domain order" do
      verdict = Obligations.decode_verdict(@table, [:gone, :open, :lost], [:new])

      assert verdict.get_total == {:missing, [:gone, :lost]}
      assert Obligations.decode_errors?(verdict)
    end

    test "a domain value listed twice is covered once it is a key" do
      verdict = Obligations.decode_verdict(@table, [:open, :open, :done], [:new, :new])

      assert verdict.get_total == :ok
      assert verdict.put_total == :ok
    end

    test "the modern values the table cannot encode, in domain order" do
      verdict = Obligations.decode_verdict(@table, [:open], [:weird, :new, :odd])

      assert verdict.put_total == {:missing, [:weird, :odd]}
      assert Obligations.decode_errors?(verdict)
    end

    test "two legacy values for one modern value is a collision" do
      verdict =
        Obligations.decode_verdict([open: :new, done: :new, cancelled: :dropped], [:open], [:new])

      assert verdict.put_get == {:collisions, [new: [:open, :done]]}
      assert Obligations.decode_errors?(verdict)
    end

    test "each colliding modern value is a group, in order of first appearance" do
      table = [a: :y, b: :x, c: :y, d: :x, e: :z]
      verdict = Obligations.decode_verdict(table, nil, nil)

      assert verdict.put_get == {:collisions, [y: [:a, :c], x: [:b, :d]]}
    end

    test "an unbounded legacy domain is a warning, an unbounded attribute is an error" do
      assert %{get_total: :unbounded} =
               verdict = Obligations.decode_verdict(@table, nil, [:new, :finished, :dropped])

      refute Obligations.decode_errors?(verdict)

      assert %{put_total: :unbounded} =
               verdict = Obligations.decode_verdict(@table, [:open], nil)

      assert Obligations.decode_errors?(verdict)
    end

    test "values compare with ===: 1 is not 1.0" do
      verdict = Obligations.decode_verdict([{1, :a}], [1.0], [:a])

      assert verdict.get_total == {:missing, [1.0]}
    end
  end
end
