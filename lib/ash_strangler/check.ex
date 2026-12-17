# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Check do
  @moduledoc """
  The SQL an estate check needs: how a mapping projects, how an identity
  normalises, and the query that counts duplicates under an identity.

  Shared by `mix ash_strangler.check`, which prints the findings as text, and
  by `AshStrangler.Estate.Obligations`, which measures them as obligation rows:
  one rendering of each expression, so the text report and the JSON report
  cannot disagree about what was measured.
  """

  alias AshStrangler.{Info, Lens, Sql.Printer, Sql.View}

  @doc "The SQL expression a lens projects on a read, over the view's read frame."
  def forward_sql(resource, %Lens{forward: forward}) do
    Printer.to_sql(forward, ref: View.read_frame(resource))
  end

  @doc "The SQL expression a single legacy column projects as."
  def column_sql(resource, column) do
    View.read_frame(resource).({[], column})
  end

  @doc """
  The SQL expression each key of `identity` normalises to, in key order.

  A key with no mapping yields `nil` in its position, so a caller can tell an
  unmeasurable identity (any `nil`) from a measurable one.
  """
  def identity_expressions(resource, identity) do
    lenses = Lens.by_attribute(resource)

    for key <- identity.keys do
      case {Info.key(resource), lenses[key]} do
        {%{attribute: ^key} = declared, _} -> column_sql(resource, declared.from)
        {_, %Lens{forward: nil}} -> nil
        {_, %Lens{} = lens} -> forward_sql(resource, lens)
        _ -> nil
      end
    end
  end

  @doc """
  The query that counts the groups of rows that collide under `identity`
  through `expressions`.
  """
  def identity_duplicates_sql(resource, identity, expressions) do
    grouped = Enum.join(expressions, ", ")

    # Ash's `nils_distinct?` decides whether two NULLs collide, and PostgreSQL's
    # default unique index says they do not. `GROUP BY` says they do, so the NULL
    # rows are excluded to match whichever semantics the identity declares --
    # otherwise every legacy row with an unset column reports as a duplicate of
    # every other, which is noise that hides the real ones.
    where =
      if Map.get(identity, :nils_distinct?, true) do
        "WHERE " <> Enum.map_join(expressions, " AND ", &"(#{&1}) IS NOT NULL")
      else
        ""
      end

    """
    SELECT count(*) FROM (
      SELECT 1 FROM #{View.from_clause(resource)}
      #{where}
      GROUP BY #{grouped}
      HAVING count(*) > 1
    ) duplicate_groups
    """
  end
end
