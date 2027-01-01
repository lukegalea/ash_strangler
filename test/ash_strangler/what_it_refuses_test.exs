# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.WhatItRefusesTest do
  @moduledoc "The guide of refusals names every verifier."

  use ExUnit.Case, async: true

  @guide "documentation/topics/what-it-refuses.md"
  @external_resource @guide

  test "names every verifier" do
    guide = File.read!(@guide)

    names =
      "lib/ash_strangler/verifiers/verify_*.ex"
      |> Path.wildcard()
      |> Enum.map(fn path ->
        [_, name] =
          Regex.run(~r/^defmodule AshStrangler\.Verifiers\.(\w+)/m, File.read!(path))

        name
      end)

    assert names != []
    assert Enum.reject(names, &String.contains?(guide, "`#{&1}`")) == []
  end
end
