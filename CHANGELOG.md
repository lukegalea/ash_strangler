<!--
SPDX-FileCopyrightText: 2026 Luke Galea

SPDX-License-Identifier: MIT
-->

# Change Log

All notable changes to this project will be documented in this file.
See [Conventional Commits](https://conventionalcommits.org) for commit guidelines.

<!-- changelog -->

## Unreleased

Update ash to 3.43.2 and mint, past their published security advisories. The versions this package accepts are unchanged: update yours too.

Require ash 3.39.1 and update dependencies so `mix hex.audit` is clean: ash (EEF-CVE-2026-126333, EEF-CVE-2026-135701, EEF-CVE-2026-137159, EEF-CVE-2026-140867) and EEF-CVE-2026-128360, EEF-CVE-2026-133555 and EEF-CVE-2026-140436.

Requires Elixir 1.20 or later.

### Fixed

- `AshStrangler.Eval.evaluable?/1` and `unevaluable/1` answer for every call the
  evaluator cannot run: a function it has no clause for (`contains`, `ago`), one with an
  argument it does not take (`round(x, 2)`, `string_trim/2`), `in` over a `MapSet`, a cast
  to a Postgres type it does not know, `parent/1` and `a[:b]`. **A facade holding one no
  longer compiles**: it compiled, and reading such an attribute raised or returned part of
  the expression itself.

- A `read_only?: true` `collapse` no longer crashes `VerifyCollapseReadsBack` at compile
  time with a `MatchError`. It writes nothing, so there is nothing to read back.

### Documentation

- The guide of refusals (`what-it-refuses.md`) has a section for
  `VerifyCollapseReadsBack`, which also says that a guard calling a function the
  evaluator cannot run (`contains`) leaves out only the states whose evaluation reaches
  it. A test holds that the guide names every verifier in `lib/ash_strangler/verifiers`;
  it does not cover the facade verifiers, and the guide does not name all of those.
- `usage-rules.md` matches the code again: a `collapse` state must read back as
  itself, a partial `set:` is held rather than refused, what a facade cannot
  compute, filter or sort, the estate's identity obligations, categories and
  `delta/2`, and `mix ash_strangler.check --strict`.

### Bug Fixes

- **A collapse state whose write reads back as another state is refused.** `collapse_lens/2`
  marks every plain collapse `invertible: :yes`, but nothing checked that the row a state's
  `set:` stores satisfies the state's own `when:` guard and fails the guards above it:
  `state :a, when: expr(p), set: [p: false]` above `state :b, when: :otherwise, set: [p: false]`
  stores a row that reads back as `:b`. `AshStrangler.Verifiers.VerifyCollapseReadsBack` now runs
  each state's write through `AshStrangler.Eval` and reads the stored row through the same lens,
  and refuses the resource naming the state, the row and what it reads as. Fix the state's
  `set:`. It does not judge a collapse with an `{:extension, _}` state or a guard `Eval` cannot
  run, a guard over a column no state writes, or the held columns of an update (the check uses the
  insert row).

- **The estate's one-writer check counts the columns an `insert_through` sets.** A `:dual_write`
  union branch that declares `insert_through ..., set: [verified: false]` writes `verified` on
  every insert that lands through it, but `AshStrangler.Estate.Report` counted only the columns
  the branch renames and its collapses write, so a second resource writing the same column went
  unflagged. The branch's `set:` columns are now among its writers (new:
  `AshStrangler.Union.Info.insert_set_columns/1`), so an estate that has such a pair now reports
  a `:writers` problem for the column; make all but one mapping `read_only? true`.

- **A migration written for a resource that already has a snapshot reverses to the previous
  layer instead of tearing it down.** `mix ash.codegen <name>` (and
  `mix ash_strangler.gen.migration`) used to render `down` as the exact reverse of `up` for
  every resource, so a resource whose layer an earlier migration had already built rolled
  back to `DROP SCHEMA "strangler"`, dropping the compatibility view, the extension store
  and the ledger table with everything in them — which failed every later rollback with
  `schema "strangler" does not exist` above a reversibility floor, and destroyed ledger
  events. Now a resource with a committed snapshot (read through the new
  `AshStrangler.Codegen.stored/1`) gets a `down` that re-runs the snapshot's statements —
  the previous layer's render, forward, all idempotent — so the earlier migration's layer is
  back in force and nothing is dropped: objects the newer render added beyond the previous
  one stay put, inert once the previous layer is restored, and where a snapshot disagrees
  with a hand-written earlier migration, a table the diff calls "added" still survives,
  because the down never derives a drop from the diff. Only a resource with no snapshot — a
  first install — keeps the tear-down `down`. Pinned by tests in `codegen_test.exs`.
- **A `decode` whose domain lists a value twice is no longer reported as not total.** The
  `GetTotal` check subtracted the table's keys from the domain with `--`, which removes one
  occurrence per element, so a legacy column with `one_of: [:a, :a, :b]` over a table with `:a`
  reported `:a` as missing. The three decode checks now go through
  `Obligations.decode_verdict/3`, which keeps the domain values the table does not cover.
  `Obligations.decode_errors?/1` says whether a verdict is one a verifier refuses on.
- **A façade filter on a `decode`d attribute selects the rows the façade would show.**
  `Translate.filter/3` rewrote `state != :finished`, and any comparison under `not`, onto
  the source column, so a source row holding a value outside the decode table (read as
  `NULL` through the façade) was selected by the translated filter and not by the façade's.
  It also rewrote a comparison with a modern value that two legacy values map to onto one
  legacy value only, and missed the rows holding the other. Now the backward rewrite is
  taken only for a comparison reached from the root through `and` and `or`, never for `!=`
  on a `decode`, and never for a `decode` whose table repeats a modern value; everything
  else is forward substitution, which is exact. `state == :finished` still compares the
  source column with its legacy value, so the source's index applies. Pinned by tests in
  `eval_test.exs` and by the laws of `Translate.Backward.plan/3`.

### Features

- **Identity obligations.** `AshStrangler.Estate.Obligations` now collects one
  obligation per identity of a strangled resource whose keys all have mappings:
  `identity:<resource>.<identity>`, a count of the groups of legacy rows that
  collide under the identity's normalised expressions, because Ash plans
  upserts against the identity. An identity with an unmapped key yields
  nothing. The SQL helpers it needs (`AshStrangler.Check.forward_sql/2`,
  `column_sql/2`, `identity_expressions/2`, `identity_duplicates_sql/3`) moved
  out of `mix ash_strangler.check`, which prints the same text as before.
- **Obligation categories.** Every obligation carries a `category` — `:value`,
  `:identity`, `:reconciliation` or `:other` — and the report counts its
  non-pass rows per category and status under `"categories"`
  (`AshStrangler.Estate.Obligations.categories/1`), with all four keys always
  present.
- **The difference between two reports.** `AshStrangler.Estate.Obligations.delta/2`
  buckets two reports' obligation rows as `added`, `removed`, `regressed`,
  `resolved` and `moved`. A `skipped` row is non-pass, so an unmeasured run
  never reads as unchanged.

- **A hop chain can start at a strangled or owned resource, and a hop names
  its relation without a deployment.** `AshStrangler.Facade.Hop.chain/1`
  accepts a strangled resource or an owned Postgres resource and returns its
  hop; the chain is the tail of the chain of a facade over it. A module that is
  not a resource, a resource that is neither a facade nor strangled nor
  Postgres-backed, and a Postgres resource whose declaration lacks its repo or
  table (or declares an empty schema) return an error tuple, where
  `chain/1` over a non-facade used to return a wrong `:facade` hop. Each hop
  has a new `relation` field, `%{repo: module, schema: String.t(), table:
  String.t()}`, read from declarations only, never from `repo.config/0`
  (`nil` on a facade hop and over storage that is not Postgres); a schema the
  resource does not declare is `"public"`. `AshStrangler.Facade.Hop.relation/1`
  returns it for one resource. `dataset` is unchanged. Closes #77.
- **A visibility probe.** `use AshStrangler.Visibility, repo: Repo, kinds:
  [...]` defines `visible/4`, `kinds/0` and `explain/4`. A kind whose
  resource is in a shared-row phase (`:read_from_legacy`, `:dual_write`,
  `:read_from_new`) is `:visible` on the first ask. A kind with an
  `observer:` waits for that observer's `ok` receipt for one change: the
  newest ledger event for the record, or the one a `change:` function names,
  never an older change's receipt. Until then it is `{:pending, :no_change}`,
  `{:pending, :projecting}` or `{:pending, :awaiting_receipt}`. An unknown kind
  or phase, no record, no ledger, a quarantined receipt and a failed query are
  errors. `explain/4` adds the phase, the path, the change id and the latency
  from the event to the receipt. The answers have the shape of
  `AshJourneys.Probe`, and the module declares that behaviour when it is
  loaded; the package does not depend on ash_journeys.
- **Trace context on the ledger.** `AshStrangler.Context` takes
  `traceparent:`, and the ledger trigger stores it in a new
  `legacy_change_events.traceparent` column when it is a well-formed W3C
  traceparent (NULL otherwise). The column comes from a new statement,
  `strangler_ledger_events_traceparent` (`ALTER TABLE ... ADD COLUMN IF NOT
  EXISTS`), and the trigger function changes, so a host with `ledger? true`
  regenerates its strangler migration. The observation drain reads the column
  as `to_jsonb(e) ->> 'traceparent'`, so it keeps working before that
  migration runs, and `Observation.source` carries `traceparent`.
- **A union branch `collapse`: states its legacy table cannot hold.** A
  `legacy` branch takes `collapse :attr do state ... end`, the decision table
  of a `strangler.source` collapse, so a column a host's state machine moves
  is read and written through the branch. Its `{:extension, column}` states
  are kept in the union's extension table and, declared before every `when:`
  guard, read first. At `:dual_write`, an insert naming the branch or an
  update that changes the column stores such a state there and holds the
  legacy columns, and a legacy-encoded state writes its `set:` and clears the
  extension state; a refused, `derived:` or unanswered value, and an update to
  NULL, raise `BranchWriteRefused`. `VerifyUnion` runs the
  `VerifyCollapseRepresentation` rules on each branch, and refuses a second
  `:otherwise`. See "A state the legacy table cannot hold" in the unions
  guide.
- **A facade `route`: one write over a value.** `route :set_state, attribute:
  :state, writes: [...], because: "..."` adds a generic action that takes the
  attribute's value and runs the facade `write` that sets it to that value. A
  value none of them sets is refused before any source action runs, naming
  the attribute and the value and quoting `because:`; an argument the chosen
  write does not accept is refused, not dropped. `VerifyWrites` checks that
  each named write sets the attribute by value, each to its own value.
- **`AshStrangler.Facade`: a resource over resources.** A facade is an Ash
  resource with no storage of its own (`data_layer: Ash.DataLayer.Simple`)
  that gives a different vocabulary to the rows of one source resource. It
  reads by calling the source's read action as the caller — the whole
  `query.filter` travels, translated, the policy filter included — and each
  `write` is a generic action that runs one named source action as the caller.
  It declares no security vocabulary and no storage actions of its own: the
  source's policies and field policies decide, a source value the caller was
  refused reads as a `%Ash.ForbiddenField{}` named for the facade attribute
  (a value computed from one is forbidden too, never computed), `sensitive?`
  is inherited and never set, the estate check places every attribute of the
  source, and the same proof obligations a strangled mapping is held to fail
  the compile. `as_of` is read-only on a facade and refused on every write;
  offset pagination only, and no count; one write is one source action.
  `AshStrangler.Facade.Info.hops/1` reads a lineage chain hop by hop — a
  facade over a facade over an owned resource is two `:facade` hops and an
  `:owned` one — with datasets named for Postgres-backed sources and edges
  classified by the same code that draws a strangled mapping. See the
  "Facades" guide.

- **`AshStrangler.Facade.Explain`: where a facade value came from.** With the
  optional `ash_provenance` dependency, `Explain.value/3` answers from a facade
  record the caller already read: a `:was_derived_from` step for each source
  attribute the value's lens reads (the facade's mapping version is the plan),
  a `:was_generated_by` step for a value with no source attribute, and an
  `:unreadable` gap, with no step and so no source identifier, for a value the
  caller was refused. A read-only or non-invertible lens explains forward, with
  its `because:` in the summary. It reads nothing, so it never widens what the
  caller could see; the source values it names are the walk's to explain next.

- **A facade `write` can name a state-machine transition and an argument-fed
  column.** `sets:` is matched against a source action's `transition_state` as
  well as its `set_attribute` changes (the target is the machine's state
  attribute's value), and `accepts:` accepts a column the action copies from
  an argument with `set_attribute(column, arg(name))`, passing the value as that
  argument. A value or column the action does not reach is still refused at
  compile time.

### Bug fixes

- **Every collapse refuses an extension state below a guard, and a value
  declared twice.** The read tries a collapse's clauses in declared order, so
  an `{:extension, _}` state declared below a `when:` guard was read after it:
  a row the guard held for read the guard's state, whatever a write had put
  in the extension table. A write takes the first clause of a value, so a
  later clause for it never took effect. `VerifyCollapseRepresentation` now
  refuses both, for a source's collapse and a union branch's, and a new
  facade verifier, `VerifyCollapseClauses`, for a facade's. The one repeat
  allowed is an extension state followed by a legacy-encoded clause, which
  reads the rows no write has put in the extension state. A collapse that
  declares its extension states first, as the guides do, compiles and reads
  as before.
- **A filter on a withheld facade attribute is refused.** A filter on a facade
  attribute whose lens reads a source field the caller may not read travelled
  to the source as caller input, where the field policy redacted it: the read
  came back empty, or, for `is_nil/1`, with every row and the forbidden
  placeholder in it, and either read as an answer. `AshStrangler.Facade.Read`
  now refuses it, as it refuses such a sort, with an
  `Ash.Error.Forbidden.ForbiddenField` naming the facade attribute; so are
  `Ash.read_one/2` and `Ash.first/3` over that filter. With the grant, or with
  `authorize?: false`, the filter answers as before. A caller who relied on the
  empty answer now gets `{:error, %Ash.Error.Forbidden{}}`.
- **A facade write is one transaction over its source.** The source row read,
  the source update and the mapping back now run in one `Ash.transact/3` over
  the source's data layer, so an error after the source update rolls it back,
  with whatever the source action wrote in its transaction. Before, the
  update was already committed and a retry wrote twice. A data layer that
  cannot transact runs as before.
- **A conditional change no longer passes as a write's route.** `VerifyWrites`
  read a `set_attribute` (or `transition_state`) with a `where:` as one the
  action always makes, so a `sets:` write over it compiled and then returned
  success with the value unchanged. A change with a condition no longer
  counts, for `sets:` and for an `accepts:` column copied from an argument; the
  refusal names the action and the condition. `Info.changes/1` and
  `Info.set_attributes/1` leave such changes out; `Info.conditional_changes/1`
  and `Info.conditional_set_attributes/1` list them.
- **A calculation over a withheld facade attribute is refused.** A
  calculation or aggregate loaded on a facade read is computed over the facade
  record, where a value the caller may not read is a forbidden field, so it
  came back `nil`, which reads as an answer, where the source refuses the
  same question. A preparation every facade read now carries,
  `AshStrangler.Facade.Preparations.RefuseWithheldLoads`, refuses it with an
  `Ash.Error.Query.InvalidQuery` naming the calculation and the attribute,
  using the check a facade sort makes. With `authorize?: false`, or with the
  grant, it computes as before.
- **A facade attribute is no more public than its source field.** A new
  verifier, `VerifyPublic`, refuses a `public? true` facade attribute whose
  lens reads a private source attribute, calculation or aggregate, naming
  both: through the facade it would reach `filter_input`, `sort_input` and the
  API extensions, which the source keeps it out of. A private facade attribute
  over a public field compiles.
- **A facade comparison of two of its attributes compares their source
  values.** The backward rewrite was taken whenever the left side was an exact
  lens, even when the right side was itself an expression: a rename's put
  returns a reference unchanged, so a facade attribute reached the source
  filter untranslated and was resolved by name there — wrong rows, a crash on
  Postgres, or a comparison against a source column the facade hides. It is
  now taken only when the right side is a literal value; a comparison of two
  facade attributes goes through forward substitution on both sides.
- **A facade builds the source query as the caller.** `Ash.Query.for_read/4`
  now receives the same `actor`, `tenant` and `authorize?` as `Ash.read/2`,
  on reads and on the write's primary-key read, so a source read action whose
  preparation narrows by the actor (or reads the tenant) narrows through a
  facade, and a write cannot update a row the caller cannot read.
- **A collapse write holds a held column on an update.** The lens's reverse
  now sees the row the write read as `:prior`, so a state whose `set:` omits a
  column keeps the column's stored value instead of writing the INSERT
  fallback over it.
- **An omitted optional `accepts:` argument is not written.** Only the
  accepted arguments the caller supplied are sent to the source action; one
  omitted no longer arrives as an explicit `nil` that clears the column. An
  argument supplied as `nil` is still written as a `nil`.
- **A facade write returns what a read of the row returns.** The update, and
  the write's own primary-key read, load the source calculations and
  aggregates the lenses read, so a lens reading a calculation no longer raises
  after the source update has committed — a retry no longer runs the source
  action twice. The mapping from a source row to a facade record lives in one
  place (`AshStrangler.Facade.Record`), used by both the read and the write,
  and a source calculation the caller may not read is an `%Ash.ForbiddenField{}`
  on the write's record, as on a read.
- **A facade's domain may not authorize less than its source's.** A new
  verifier refuses at compile time a facade whose domain resolves a laxer
  `authorize` setting than its source's domain (`:when_requested` <
  `:by_default` < `:always`): a facade reads and writes its source with the
  authorization its own domain resolved, so the laxer setting would reach the
  source unchecked where a direct call would have been authorized. A facade
  over a facade compares with the source facade's domain.
- **A facade's generated `:read` carries the read schema's defaults.** It was
  built as a bare struct, so `get?` and other defaulted options were `nil`, and
  code that reads the action (`not action.get?`) raised `ArgumentError`. It is
  now built through the DSL, like a read written by hand.
- **A schema or table whose name contains a dot is found by the twin, not by splitting a string.**
  The ledger drain and `AshStrangler.Observation.Baseline`, the generated ingester, `mix
  ash_strangler.check` (twin freshness, catalog read, identities, ledger backlog) and `mix
  ash_strangler.gen.twin` took the schema from the first dot of the relation's logical name, so
  `"odd.schema"."t"` read as schema `odd`. They read it from the twin now
  (`AshStrangler.Twin.schema_and_table/1`). What a person types is read as SQL reads it
  (`AshStrangler.Sql.Relation`): `gen.twin --relation`, `--secret` and `snapshot --head-from` accept
  a double-quoted name that holds dots. Logical names and the SQL of an ordinary schema are unchanged.
- **`ash_archival` is an optional dependency in every environment.** It was declared for dev and
  test only, so a host compiled this package without ordering `ash_archival` first, and the
  archive paths compiled with "module is not available" warnings. A host without archival is
  unaffected; one with it is now held to `~> 2.0`.
- **A `source:` on a strangled resource's own attribute is refused at compile time**
  (`VerifyOwnSourceNames`). The view names each column after the attribute while Ash reads and
  writes it by `source:`, so the first query failed at runtime with `column ... does not exist`.
  The error names each attribute and offers two ways out: rename the attribute, or put the legacy
  name on the twin, which does support `source:`. It applies while a view stands in for the table;
  from `:read_from_new` the resource owns its table and `source:` is accepted. A resource that
  carried one needs it removed.
- **A mixed-case legacy relation is quoted wherever the view, the triggers and `mix
  ash_strangler.check` name it.** `legacy."Mixed_Items"` was printed `legacy.Mixed_Items`, which
  PostgreSQL folds to `mixed_items`: the view, the key index and its drop, the `INSTEAD OF`
  triggers, a joined relation and the check task's null, cast, column-type and fan-out queries all
  failed. `Twin.sql_relation/1` spells the relation through the printer's identifier rule, and a
  lowercase name stays bare, so the SQL for every existing relation is unchanged. `Twin.relation/1`
  is still the logical name that a report prints and a derived key hashes. A join's `on:` columns
  go through the same rule.
- **The reconciler, the reverse view and its triggers, unions, derived views, the
  obligation assertions, the observation baseline and the ledger trigger quote a mixed-case
  relation too.** They interpolated the logical name into `FROM`, `UPDATE`, `DELETE FROM`,
  `CREATE VIEW` and a trigger's `ON`, so a
  mixed-case legacy relation (or a mixed-case view table, for the reconciler) was folded to
  lowercase and the statement failed. A lowercase name stays bare, so existing SQL is unchanged.
- **The trigger and function names of a long view no longer collapse into one.** PostgreSQL cuts an
  identifier to 63 bytes. `strangler_<table>_insert`, `_update` and `_delete` overflow from a table
  name of 47 bytes, and from 52 the cut removes the operation altogether: the three were one object,
  each `CREATE OR REPLACE` replaced the last, and a write the view could not carry by itself was
  refused. A name that overflows keeps the name PostgreSQL stores (cut to 63 bytes on a character
  boundary, and now spelled out in the generated SQL) when the three cut names are distinct, which
  they are for a view table of 47 to 51 bytes, so those existing triggers and functions are not
  renamed. Only names that would collide become a table prefix and a hash of the table, the rule
  `:read_from_new`'s triggers already followed. A name that fits is unchanged.
- **Trigger and function names for a non-ASCII table stay within 63 bytes.** The overflow prefix was
  25 graphemes, which for multi-byte characters could exceed the limit and let PostgreSQL cut the
  operation off again. It is now at most 25 bytes, ending on a character boundary, in both the
  forward and the reverse triggers.
- **A union key index whose relation lives in a schema that contains a dot drops correctly.** The
  index's `down` statement found the schema by splitting the spelled relation on its first dot, so a
  branch twin in `"odd.schema"` produced `DROP INDEX IF EXISTS "odd.strangler_...` — an unterminated
  identifier — while the `up` had installed the index in the right schema. The schema now comes from
  the twin, spelled through the printer's identifier rule, the way the derived view's key index
  already qualifies its own drop. A twin with no schema leaves the drop unqualified, as before.

### Documentation

- The reconciler documents that a hand-written `relation:` is a SQL `FROM` item, used verbatim:
  a caller naming a mixed-case relation quotes it itself (`~s(legacy."Users")`), because the
  unquoted spelling folds to lowercase, and the derived config already spells both sides that way.
- `estates.md` says `--strict` with `--no-data` is refused for `--estate` too.
- `phases.md` calls out that a legacy `INSERT` at `:read_from_new` which leaves out a mapped column
  stores `NULL` rather than the legacy default, a documented limit, with the workaround (a default
  on the view in the cutover migration).
- `phases.md` and the dual-write trigger's module doc say what a `DELETE` does at `:dual_write`,
  pinned by tests: an Ash destroy on a resource that uses `AshArchival` reaches the compatibility
  view as an `UPDATE` of the mapped archive column, so the legacy row stays, archived; the only
  `DELETE`s the dual-write `INSTEAD OF DELETE` sees are deliberate hard deletes (a destroy action
  in `exclude_destroy_actions`, a resource without archival, SQL against the view), and it deletes
  the legacy row for those. No behaviour change.

### Features

- **A lens over Ash resource attributes, with no twin, and a BEAM evaluator for it.**
  `AshStrangler.Lens.over/3` builds the lenses of a façade over any Ash resource (casts come from
  the two Ash types, not from Postgres), and `AshStrangler.Obligations.over/3` decides their
  obligations without a relation, adding `PutNotNull` for a put the source's `allow_nil? false`
  would refuse. `AshStrangler.Eval` evaluates `get` and `put` for the tier 1 and tier 2 grammar with
  SQL's `NULL` semantics, held equal to the printed SQL by property tests, and refuses a node it
  cannot evaluate by name; a source value the viewer may not read stays a forbidden field.
  `AshStrangler.Translate` pushes a filter or a sort over the façade's attributes through the
  forward lens onto the source, rewriting an exact comparison onto the source column and refusing,
  never dropping, what it cannot translate. Twin-backed lenses and obligations are unchanged.
- **A tenant reached from the legacy row through a declared chain** (`tenant_of ..., through:`).
  Some legacy rows carry no column that is, or references, their tenant: an invitation names a
  tendering process, which names a plan event, whose plan's lowest property names the
  enterprise. Opt-in, `through:` declares the lookups as a list of alternative chains of hops
  `{relation, match, take}` starting at the single twin column `from`; the first chain that
  reaches a value wins, and a hop that matches several rows takes the lowest `take`. The view
  packs the end of the chain as the tenant and carries it as the hidden tenant part, so
  `AshStrangler.Inversion` reads the branch as before (by value, without a legacy index). Estate
  check E5 holds the chain to tenant closure: the kind has one part, every hop's relation and
  columns are in the catalog, every hop follows a validated foreign key from the value so far
  (either direction, or both onto the same column), and every chain ends on the kind's home or a
  validated foreign key onto it, no wider than the part. Nothing is inferred: without `through:`
  a `tenant_of` over a column that is not the home, or has no foreign key onto it, is refused as
  before.

- **Two union branches may share a key namespace when both declare it** (`shares_key_with`). One
  legacy entity can reach a union through either of two branches, chosen by a column of the row
  (a property held by an organization, or by one person through a link table), and keep the
  same id either way, so references resolve and the id survives a move between branches.
  `VerifyUnion` accepts a shared `uuid_v5` namespace or `uuid_v8` kind only when every branch of
  the group names every other: a one-sided declaration is refused naming both branches, as is
  one naming the branch itself, an unknown branch or a branch keyed in another namespace. The
  estate registers an error obligation per group, `key-disjoint:<view>:<a>+<b>`, a census of the
  distinct ids those branches put in the view and of how many come from more than one of them.
  `AshStrangler.Inversion` is unchanged: each branch's arm already comes from its own tenant
  kind. A union that declares nothing is unaffected.
- **An optimistic lock on an attribute projected as a `constant` is refused at compile time**
  (`VerifyOptimisticLock`). A constant has no legacy column, so the view answers the same value
  for every row: Ash's `optimistic_lock/1` filter always passed, and its increment wrote to a
  column the view cannot carry, which failed or stored nothing at the first update. The check
  covers update actions and soft destroys, with the lock in the action or in the top-level
  `changes` block. It applies while a view stands in for the table; from `:read_from_new` the
  attribute is stored and the lock is accepted. A host whose base resource locks every update
  gives a strangled read model that projects its version column as a constant that base's
  opt-out.
- **`mix ash.codegen` covers the strangler layer, opt-in by attachment.** `AshStrangler.Codegen`
  is a Spark extension that exports `codegen/1`. Attach it to a domain
  (`extensions: [AshStrangler.Codegen]`) and `mix ash.codegen --check` raises
  `PendingCodegen` naming each resource whose rendered DDL differs from its committed snapshot,
  `--dry-run` prints the pending statements, `mix ash.codegen <name>` writes
  `<version>_<name>_strangler.exs` (one per repo) and refreshes the snapshots, `--snapshots-only`
  seeds them, and `--dev` refuses while anything is pending. A host whose domains do not attach it
  sees no change. Snapshots live in `priv/strangler_snapshots/<repo>/<resource>.json`; the root
  and the migration suffix are configurable with `config :ash_strangler, AshStrangler.Codegen`.
  Public API: `pending/1`, `rendered/0`, `write_snapshots!/1`, `snapshot_path/1,2`,
  `next_migration_version/1`. `mix ash_strangler.gen.migration` refreshes the snapshots of the
  resources it writes when their domain attaches the extension. `Migration.resources/1` now loads
  the application config itself. See the [codegen guide](documentation/topics/codegen.md).

- **A legacy `DELETE` at `:read_from_new` cascades `AshArchival`'s `archive_related`:** the reverse
  view's `INSTEAD OF DELETE` archives, in the same statement as the owned row, the related rows
  `AshArchival` would archive — for each relationship in declared order, the not-yet-archived
  destination rows related to a row the statement archived, stamped in the destination's own
  archive column with `now()`, recursing through each destination's `archive_related`. One
  statement of data-modifying CTEs chained with `RETURNING`, so the `DELETE` and its cascade commit
  or fail together; a `DELETE` of an already-archived row cascades nothing. Only the archive column
  is stamped: the destination's destroy action, changes and notifiers do not run (a strangled
  destination's ledger records the update). A relationship a trigger cannot follow faithfully is
  refused at compile time by the new `VerifyArchiveRelated`, at every level, naming the resource,
  the relationship and the reason: `many_to_many`, `manual`, `no_attributes?`, a `filter`, a
  `has_one` with `from_many?`, a destination outside `AshPostgres.DataLayer`, in another repo,
  without a table, with `:context` multitenancy, temporal, strangled at `:read_from_legacy` or
  `:dual_write` (its table is still the compatibility view over the legacy table; it can be
  cascaded once it reaches `:read_from_new`), not using `AshArchival.Resource` or whose primary
  destroy does not archive, `archive_related_arguments`, and a cycle. No opt-out: a resource at `:read_from_new` with such an `archive_related` no longer
  compiles until the relationship is removed from the list or changed. New:
  `AshStrangler.Sql.ArchiveCascade`.
- **An opt-in insert route through a union's legacy branch (`insert_through`):** a host that must
  create rows in a legacy table while `:dual_write` can declare it on the branch:
  `insert_through because: "..."`, optionally with `insert_through [:a], because: "..."` to narrow
  the written columns and `set: [processed: true, verified: false]` for legacy columns set to a
  constant. An insert naming the branch (`NEW."__branch" = '<branch>'`) — the only way to reach
  the route, the host's per-row choice — then lands in the legacy table: the trigger inserts the
  legacy row with the branch's plain `map` columns and the constants (the legacy table allocates
  its own key, so the route writes no key column), upserts `extension` columns under the key the
  new row derives, and returns the view row of that key, so `RETURNING` carries the key, `__branch`
  naming the branch, and every default. A supplied value for a column the insert cannot write (an
  expression, constant or unmapped column, a `not_written_back` column, a column a `set:` constant
  claims, a column read from a key-forming legacy column, or the key) is refused with the same
  `BranchWriteRefused` as any refusal, naming the column. Absent the declaration nothing changes:
  an insert naming the branch is refused and inserts land in the owned branch, and the
  owned-branch insert path is untouched. The verifier refuses `insert_through` on a branch that is
  not at `:dual_write`, on the owned branch, a `set:` constant naming a column the twin lacks or
  one it types incompatibly, and a named column the insert cannot write.
  `AshStrangler.Migration.render_move/2` picks the changed insert function up — a
  `CREATE OR REPLACE FUNCTION`, no new trigger. New: `AshStrangler.Union.Info.insert_through/1`.
- **A legacy `DELETE` at `:read_from_new` archives the row when the resource uses `AshArchival`:**
  the reverse view's `INSTEAD OF DELETE` used to delete the owned row, which destroyed what the
  new application and its audit trail still needed. For a resource with `AshArchival.Resource` and
  a destroy action that archives, it now stamps the archive attribute (the column `AshArchival`'s
  own destroy sets) with `now()` and keeps the row; `DELETE ... RETURNING` and the row count still
  report one row. A second `DELETE` of an archived row is `DELETE 0` and does not re-stamp it. The
  ledger records the archive once, as an update. A resource without archival still deletes the
  owned row. The reverse view does not hide archived rows (the archive reads as the legacy
  `deleted_at`, and an un-delete must find the row); `archive_related` is cascaded in the same
  statement (above). A resource that archives always gets the `INSTEAD OF DELETE` trigger, because a
  plain view would delete the owned row; where the view is otherwise plain it is the only
  trigger, so `INSERT ... ON CONFLICT` keeps working. New:
  `AshStrangler.Sql.ReverseTriggers.archive_column/1`.
- **Regenerating a migration adds new owned columns and rebuilds changed views:** `CREATE TABLE IF
  NOT EXISTS` left an installed table untouched, so a column declared later never reached it and
  consumers hand-wrote `ALTER TABLE`. Every table the generator owns (a union's owned table, a
  union's and a resource's extension table) is now followed by `ALTER TABLE ... ADD COLUMN IF NOT
  EXISTS` for each declared column. A `null?: false` column with no default is refused with a
  clear message while the table holds rows (add it nullable, backfill, set `NOT NULL`); rolling
  back never drops an added column. A view whose installed column names are not a prefix of the new
  list (a column inserted mid-list, renamed, removed or reordered) used to fail with
  `CREATE OR REPLACE VIEW`; a statement ahead of it now drops the view with a plain `DROP VIEW`
  (no `CASCADE`, so a dependent object fails loudly) and the view and its `INSTEAD OF` triggers are
  created again. An unchanged or appended view is replaced in place and keeps its grants. A column
  whose type changed is still refused by PostgreSQL. `render_move/2` adds new extension columns
  and still refuses a changed column list. New statements:
  `<name>_add_columns`, `<name>_add_columns_guard` and `<view>_reshape`.
- **`mix ash_strangler.gen.migration --only A,B`** renders the migration for the named resources,
  unions or deriveds only; an unknown name is an error.

- **A union `:dual_write` update assigns only the columns it changed:** the trigger's `NEW` and `OLD` are
  both the view scan, so a column the statement left alone carried a value that could predate a
  concurrent commit to the legacy row, and assigning it back reverted that commit. Each legacy column is
  now `col = CASE WHEN NEW.x IS DISTINCT FROM OLD.x THEN <new> ELSE col END`, and the extension upsert
  overwrites only the changed extension columns. Writing a column back to the value the scan showed is
  indistinguishable from not writing it, as with a twin's `on_update: :changed_columns`.
- **The Clarity "Strangler Mapping" tab shows the mapping, not a count:** it was a relation-level
  Mermaid overview whose edges read "9 mapped, 3 read only". It is now Markdown, rendered by the new
  `AshStrangler.Diagram.Report`. A resource gets its phase, write mode, view and legacy relations
  (with the join), then one row per attribute: the legacy column, the SQL or combinator, the
  direction a value travels and the mapping's own `because:`; the read-only attributes are named
  with their reasons; unmapped, constant and extension attributes are rows too; and legacy columns
  no mapping reads and `retired` columns are listed. A domain or an application gets an index of
  which resources each legacy relation feeds and a one-row-per-resource summary naming its
  read-only and unmapped attributes, then every resource's section. `Diagram.Mapping` and
  `Diagram.Overview` are unchanged and still draw the README and `mix ash_strangler.gen.diagram`.
- **`:read_from_new` carries the old application's writes and every column it reads:**
  - The reverse view now has one column per twin attribute, in the twin's declared order (it was
    sorted by name), named through `Twin.column!/2` and the printer's identifier rule, so a
    CamelCase column or a `key.from` with a `source:` rename is spelled as the legacy schema spells
    it. References to the owned table use the owned attribute's own column name (`source:`).
  - **New `AshStrangler.Sql.ReverseTriggers`:** `INSTEAD OF INSERT`, `UPDATE` and `DELETE` on the
    legacy-named view, as the docs promised. Each lens's forward expression is rendered over
    `NEW.<legacy column>`, so a legacy write stores what a backfill would have stored; the owned
    key comes from the forward view's key expression and the legacy key is stored as `legacy_id`.
    Attributes with no legacy source are not assigned. `RETURNING` reports the re-read row, and a
    write that cannot be carried raises (a changed key, a retired column, a `decode`d value with no
    counterpart, an `UPDATE` of a vanished row, an `INSERT` with no key and no sequence on
    `legacy_id` to allocate one). An `UPDATE` assigns only the columns whose legacy source the
    statement changed. A mapped column an `INSERT` leaves out is stored as `NULL`; a legacy
    `DEFAULT` belongs on the view (`ALTER VIEW ... SET DEFAULT`). They are emitted only when a
    plain auto-updatable view cannot carry the write: a derived key, a computed column or a legacy
    column read by more than one attribute needs them; an `:identity` key with no `legacy_id`
    and plain renames does not, and keeps `ON CONFLICT`.
  - **New `retired [:column], because: "..."` in a `source`:** declares twin columns the old
    application no longer reads. `VerifyReverseMappable` now refuses `:read_from_new` for any twin
    column that no mapping writes and that is not retired, naming the columns and the options. A
    retired column renders as `NULL` cast to its PostgreSQL type, in the twin's column position.
    **Breaking for a resource at `:read_from_new`:** map or retire every twin column. An
    `:identity` key on a resource with no `legacy_id` attribute is no longer refused by the
    reverse view; it exposes the owned key. A reverse view an earlier version deployed has its
    columns sorted by name, and `CREATE OR REPLACE VIEW` cannot reorder them, so drop it in the
    same migration.

- **`mix ash_strangler.check` compares a twin with the live catalog:** for each column a twin
  declares, the check re-derives what `mix ash_strangler.gen.twin` would write today and compares.
  A value set that grew (an enum label or `CHECK` value the twin's `one_of` lacks) fails, naming the
  mappings that read the column; a changed coarse Ash type fails; a narrowed set, a `one_of` the
  catalog no longer yields, and a differing `allow_nil?` warn. Value sets compare as sets, a
  hand-written twin is held only to what it declares (by its `source:` column names), and a relation
  that is absent stays a failure of the freshness check. A new warning-level "column types" step
  asks Postgres for the type each mapping yields, without executing it, and compares it with the
  type the attribute stores; a Postgres enum and a type with no Ash type are reported, not
  collapsed, and `--strict` counts them, because nothing was compared for them. A passing type does
  not show that every row casts.
- **`AshStrangler.Twin.Introspection`:** what the twin generator decides about a relation (the
  columns with their Ash types and value sets, the identities and unique sets, the coarse type
  comparison), callable from a task that does not load Igniter. `mix ash_strangler.gen.twin` writes
  the same files through it. `AshStrangler.Snapshot.Catalog.read/2` reads the catalog through any
  function that runs SQL, and `AshStrangler.Snapshot.Types.ash_type/1` exposes the type table.

- **Union write-through:** a `legacy` union branch takes `not_written_back [...], because:` (the
  columns a `:dual_write` update drops, which no longer count as writers of a shared legacy
  column), `extension [...]` (columns stored in `<view>_extension`, joined into the view and
  upserted by the update trigger, never written to the legacy table) and `refuse_delete because:`
  (a `:dual_write` delete raises `BranchWriteRefused`). A union takes `security_definer true`
  (trigger functions `SECURITY DEFINER SET search_path = pg_catalog`) and `functions_schema`.
  `AshStrangler.Migration.render_move/2` renders the move of an installed union: extension tables,
  `CREATE OR REPLACE VIEW` and `CREATE OR REPLACE FUNCTION`, no owned table and no trigger, and it
  refuses a changed view column list. `Union.Info.lens_kinds/2` gains the kind `:extension`.

- **`mix ash_strangler.check --strict`:** exits non-zero on every outcome that could not be
  measured, not only on a failed assertion: every `????` line (including a repo that could not be
  resolved or started), the two warnings that say nothing was measured (a required attribute no
  mapping accounts for; an identity key with no mapping), and no resource found, which includes a
  `--domain` that names no domain. Without it a gate could go green having measured nothing.
  `--strict` together with `--no-data` is refused at startup (see Fixes).

- **Union branch `filter`:** a `legacy` branch takes `filter expr(...)`, an expression over its
  twin's columns printed as the `WHERE` of the branch's select, so a relation that mixes kinds of
  row can feed several branches or only the rows a resource is about. The filter's columns are
  claimed as read in an estate, and `VerifyUnion` refuses a filter over a column the twin lacks.

- **Predicate inversion (L7):** a union with a `tenant` column exposes the tenant
  key's integer parts as hidden last view columns `__tenant_p<i>` (uncast on a
  legacy branch, `NULL` on the owned one). `AshStrangler.Inversion.filter/3` and
  `where_sql/2` rewrite `tenant = $1` into per-branch comparisons on them, so the
  legacy table's existing index serves the read instead of a scan evaluating the
  packing expression. The owned branch keeps the original predicate, and a branch
  whose kind does not decode the key contributes nothing. Plan-shape tests on
  PostgreSQL 18.
- **Derived rows:** `use AshStrangler.Derived` presents zero or more canonical
  rows per row of one legacy relation as a read-only view: `slot`s (a fixed
  place in the legacy row), `synthesized` rows (computed values) and
  `element`s of a jsonb array. A `filter` applies to a source or to all of
  them. An integer element is accepted only when it is a JSON number with an
  integer value in the 32-bit range (`12.5`, `1e10`, `"12"` are refused, never
  cast), a text element only when it is a JSON string, and a repeated element
  yields one row. `VerifyDerived` refuses unanswered columns, reads of columns
  the twin lacks and an unknown logical kind. Derived views are generated by
  `Migration.statements/1` (`config :ash_strangler, deriveds: [...]`) and claim
  the twin columns they read in an estate.
- **Logical keys:** `logical :name, 0x010` in a key-kind registry declares a
  kind for rows derived from others. `KeyKinds.logical/3` is a UUID version 5
  over the components, in a namespace made from the estate tag and the kind's
  tag; `logical_sql/3` is the same in SQL, and the two agree.
- **Tenant kinds and `tenant_of`:** `kind ..., tenant?: true` marks a packed
  kind as naming a tenant; `tenant_of :column, kind: {Registry, :kind}, from: ...`
  answers a union branch's or derived source's column with it.
- **Estate check E5:** tenant closure (`AshStrangler.Estate.Tenancy`). A union
  or derived view that declares a `tenant` column must derive it on every legacy
  branch or source through a tenant key kind, and the column must be
  `null?: false`.
- **Obligation registry and report:** `AshStrangler.Estate.Obligation` and
  `AshStrangler.Estate.Obligations` collect an estate's obligations (the
  assertions a resource's mappings could not decide, the census of elements a
  derived view refuses, and a plug-in's `obligations/1`) and measure them.
  `mix ash_strangler.check --estate [Estate] --report FILE` writes the result
  as canonical JSON (`ash_strangler.obligations/1`, keyed by the catalog's
  sha256, sorted, no timestamp) and exits 1 on a failed or unmeasurable
  obligation or an estate problem.
- **Union sources:** `use AshStrangler.Union` declares one canonical relation
  over one or more legacy branches (each a twin with its own phase and a
  declared `refused_because`) and one owned branch. It generates the owned
  table, a key index per branch, a `UNION ALL` view with a `__branch` column,
  and `INSTEAD OF` insert, update and delete triggers: inserts land in the
  owned branch with a correct `RETURNING`; a write to a legacy branch in
  `:read_from_legacy` is refused as `AshStrangler.Error.BranchWriteRefused`
  with the declared reason; in `:dual_write` updates and deletes are carried
  to the legacy table. `AshStrangler.Union.Info` exposes the branch phases and
  the lens kind of each column (`:column`, `:expression`, `:constant`,
  `:null`, `:owned`) for host verifiers. `VerifyUnion` refuses unanswered or
  unknown columns, missing or shared keys, a twin that is not one and a mapping
  over a column the twin lacks. See the unions guide for the concurrency
  behaviour.
- **Estate check E8:** the phase lattice and the carry rule
  (`AshStrangler.Estate.Phases`). A resource or legacy branch at
  `:read_from_new` or later may not leave a column of its relation `deferred`
  or `legacy_only`, and nothing may read a relation a branch has
  decommissioned. Unions listed in an estate claim their twin columns.

- **Pinned schema snapshots:** `mix ash_strangler.snapshot capture|derive|verify|drift|load`.
  A snapshot directory holds a normalised `pg_dump --schema-only`
  (`schema.sql`), an optional `extensions.sql` preamble, a `catalog.json`
  derived deterministically from them on a scratch database
  (`ash_strangler.catalog/1`), and a `lock.json` of hashes, migration heads and
  provenance (`ash_strangler.lock/1`). `verify` (G-SNAP) re-derives and compares
  byte for byte; `drift` (G-DRIFT) diffs a live database against the catalog,
  with an allow-list, and ignores this package's own `strangler_*` triggers.
- **`gen.twin --from-snapshot`:** twins generated from a catalog with no live
  database. Live generation now goes through the same catalog, so both paths
  type columns identically (`AshStrangler.Snapshot.Types`).
- **V-SNAPSHOT:** a twin may declare `twin do snapshot "…/catalog.json" end`.
  The catalog becomes an `@external_resource`, and compilation fails, naming
  each column, when the twin's attributes, types, value sets, nullability or
  primary key disagree with it.
- **Secret columns:** `twin do secrets [...] end` (or `gen.twin --secret
  schema.table.column`). A secret is never a twin attribute, a mapping that names
  one does not compile, and `gen.twin` preserves the declaration across
  regeneration.
- **Watched twins:** `twin do watch "channel" end` installs a notify-only,
  key-only trigger through `gen.migration` (`AshStrangler.Sql.Watch`).
- **Packed keys (`{:uuid_v8, Registry, :kind}`):** an invertible key
  strategy. A key-kind registry (`use AshStrangler.KeyKinds`, `key_kinds do
  estate ...; kind :name, 0x001, parts: [{"schema.table.column", 32}] end`)
  gives each kind a 12-bit tag, and `AshStrangler.UuidV8` packs one or more
  16/32/64-bit integer parts (94 bits at most) into a version 8 UUID behind a
  16-bit estate tag. The Elixir encoder and the SQL printer agree, and the SQL
  is immutable, so the view's id has an expression index. Ids sort in legacy
  key order within a kind. `VerifyKeyKinds` refuses reused, reserved or
  out-of-range tags, over-wide kinds, and, against a snapshot, nullable,
  non-integer or wider-than-declared parts.
- **Composite keys:** `key :id, from: [:a, :b], strategy: {:uuid_v8, ...}`,
  for resources in `:read_from_legacy` without `notify?` or `ledger?`.
- **V-KEY (`VerifyKey`):** a packed key must name exactly its kind's columns on
  a pinned twin, each a `NOT NULL` integer no wider than its part, holding a
  non-partial unique key. An `:identity` key on a pinned twin must be a unique
  `NOT NULL uuid`.
- **References:** `reference :member_id, kind: {Registry, :member}, from:
  :member_id` (or a list of columns) maps a legacy foreign key to the packed
  id of the row it names. Writes decode it back to the legacy integers, and an
  id of another kind fails the write. **V-REF (`VerifyReferences`)** proves
  closure from a validated foreign key in the snapshot, or requires `soft:
  "reason"`, which becomes a `reference_closure` assertion counting dangling
  rows in `mix ash_strangler.check`.
- **Twin authorizer:** `twin do system_actor Check end` (with
  `authorizers: [Ash.Policy.Authorizer]`) adds a policy that only the system
  actor passes. A twin with a `bypass`, or without the authorizer, does not
  compile. `gen.twin --system-actor Check` writes both and keeps them on
  regeneration.
- **Fixture writers:** `AshStrangler.Twin.Fixture.insert!/3` and
  `insert_all!/3` write legacy rows through a twin's columns, under the
  database's constraints, for seeds and tests.
- The "Keys and references" guide and the `AshStrangler.KeyKinds` DSL
  reference.
- **`AshStrangler.Twin` DSL reference** (`documentation/dsls/DSL-AshStrangler.Twin.md`)
  and the "Snapshots" guide.
- **Estates:** `use AshStrangler.Estate` declares one disposition for every
  relation and column of a snapshot catalog. `mapped` and `secret` are computed
  from the listed resources' mappings and their twins; `carried`, `deferred`
  (`wave:`, `target:`), `legacy_only` and `dead` are declared with `because:`;
  `residue` lists live-only relations and `open_reference` accepts a foreign
  key that is not closed. `VerifyEstate` checks declarations against the
  catalog at compile time. The `:ash_strangler_estate` Mix compiler checks
  coverage (exactly one disposition per column), whole-relation consistency,
  writer linearity across resources and foreign-key closure from mapped
  columns, and runs plug-ins. `AshStrangler.Estate.Plugin` lets a host claim
  columns its own machinery reads and add its own checks.
  `mix ash_strangler.estate --manifest` exports the `ash_strangler.estate/1`
  manifest; `AshStrangler.Estate.drift_allow/1` turns residue into drift allow
  patterns. The "Estates" guide and the `AshStrangler.Estate.Dsl` reference.

### Fixes

- **Writes name a legacy column the way reads do:** a twin attribute that carries `source:` (the
  generator writes it for a camel-case column or a name an atom cannot be) was read through
  `AshStrangler.Twin.column!/2` but written under its attribute name, so the generated `INSTEAD OF`
  triggers inserted into, assigned to and located rows by a column that does not exist
  (`column "approved_at" of relation "loans" does not exist`), on the key column as well as the others.
  Every statement now spells the column through the new `AshStrangler.Sql.Printer.column/2`
  (`Twin.column!/2`, quoted by `Printer.identifier/1`, now public). A lowercase column stays bare, so
  the SQL generated for an ordinary column is byte for byte what it was. The same mistake is fixed
  where it was repeated: the notify trigger and the change ledger (both read `affected.<attribute>`
  inside a savepoint, so a camel-case key skipped the notification or the event with only a
  `WARNING`), the ledger's `primary_key` payload, which is now keyed by the column's real name and
  read that way by the observation projector, the baseline and the generated ingestion module, the
  reconciler's legacy key, the watch trigger and the twin fixture writer (a quote in a column name),
  the `touch()` and hold renderings, and the SQL assertions `mix ash_strangler.check` measures.
  `AshStrangler.Backfill` quotes a column instead of refusing one that is not a plain identifier.
  **The ledger's `primary_key` key changes for a key column whose name differs from its attribute's:**
  events written before the upgrade carry the attribute name. Ordinary columns are unaffected.

- **A column with no forward expression is typed:** `unmapped [...], as: :null` rendered a bare
  `NULL` in the view, which PostgreSQL types as `text`, so `created_by_id = other.id` on a `uuid`
  attribute failed with `operator does not exist: text = uuid`. It now renders `NULL::uuid` (the
  attribute's Postgres type). A type the printer's table does not name keeps the bare `NULL`.
  **Existing installs with such a column of a type other than `text` need a `DROP VIEW` and
  `CREATE VIEW`:** `CREATE OR REPLACE VIEW` cannot change a column's type, so re-running a
  regenerated migration over a view built by an earlier version fails with
  `cannot change data type of view column`. A `:string` attribute was `text` already and replaces
  in place.

- **`ash_strangler.check` reads a twin identity's backing index by its key columns:** an
  expression index (`UNIQUE (tenant_id, lower(email))`) no longer reads as a unique `tenant_id`, and
  `INCLUDE` columns no longer count towards the set an index enforces.

- **Docs:** "regenerating is safe" now says what it covers. Re-running unchanged statements is safe;
  a change of shape (rename, retype, drop, reorder) is refused at migrate and needs a written
  `DROP VIEW` and `CREATE VIEW`.

- **`mix ash_strangler.check` now evaluates its casts.** The cast query was
  `SELECT count(*) FROM (SELECT <projections> ...) projection`, and Postgres removes projected
  expressions nothing reads from the plan, so no cast was ever run: a row holding `'abc'` under
  `(note)::int` counted as one row and passed. It now counts the whole projected row, so a stored
  value that cannot be cast raises, and the per-attribute retry names each attribute that holds one.
  `--no-data` still skips it. **A run that was green can turn red.** That is the check doing what it
  always said it did. The pass line and the docs ("the rows that will not cast") are now true.
- **`mix ash_strangler.check` no longer counts an invalid unique index as enforcing a twin
  identity.** The `pg_index` read now requires `indisvalid`, so the index a failed
  `CREATE UNIQUE INDEX CONCURRENTLY` leaves behind is reported as an identity Postgres does not
  enforce.
- **`mix ash_strangler.check` reads a twin's unique indexes by schema and relation name,** not
  through `$1::text::regclass`. A mixed-case relation is found, and a relation that has been dropped
  is a plain `FAIL` of the freshness check, with no `????` and no second line for twin identities
  beside it.
- **`mix ash_strangler.check --strict --no-data` is refused.** One says to fail on anything that was
  not measured and the other says to measure nothing. The task now raises at startup, before any
  check runs, and exits non-zero. It used to exit 0. The moduledoc and the docs said so and now say
  the opposite.
- **`documentation/topics/what-it-refuses.md` agrees with the code on an unreachable database:** it
  fails the task. The page said a check that could not run for want of a database did not.

- **`mix ash_strangler.check` names an unreachable database as one.** A connection error in the
  cast check used to be retried per attribute and reported as `cast <attribute>` failing for every
  mapped attribute. It is now reported once per resource, as `database could not be reached`, and
  still fails the task in the default mode. The moduledoc no longer says an unreachable database
  reports `????` and passes.

- **Union `:dual_write` updates no longer fail for every row.** The trigger
  casts each value to the legacy column's own type (a declared `:string` over an
  integer column used to raise), and `VerifyUnion` refuses two columns mapped
  from one legacy column on a `:dual_write` branch (the update would assign it
  twice). A column read from the legacy column that forms the key is read-only
  on that branch, so an update can no longer re-key a row, and the trigger
  raises if the re-read finds no row.
- **A union's owned insert refuses a supplied key that is already in the view**,
  so an id stays unique across branches.
- **Estate check E5 checks tenant closure.** The columns a `tenant_of` packs
  must be the tenant kind's own home columns or have a validated foreign key
  onto them in the estate's catalog; before, any column passed.
- **Estate check E8's carry rule counts whose column it is.** A column that only
  another module maps (a derived view over the same twin, say) no longer lets a
  resource or branch move to `:read_from_new`.
- **The obligation report counts what an assertion counts.** A `count(*)`
  assertion reports its number (not one), and an undecoded value of `0` is no
  longer read as no violations. `Obligation` has a new `:count` shape.
- **The element census counts a non-array value at the path** (a number, a
  string, an object) as one refused element, instead of dropping it unseen.
- **Logical keys include the twin's relation and escape their separator.** Two
  derived views of one kind no longer give the same id to equal parents, and a
  backslash or unit separator inside a text component cannot move a boundary.
  Ids of derived rows change with this release.
- **The ledger trigger builds its row image inside the savepoint.** A legacy
  migration that renamed or dropped a column the twin still names made every
  write to that table fail with `42703`; the event is now skipped with a
  `WARNING` and the legacy write commits.
- **An IN-list `CHECK` is read as a value set only when it is nothing else.**
  A constraint that combined the list with `OR`, `AND` or `NOT VALID` used to
  yield every quoted literal in it, so twins got a wrong `one_of` and drift
  missed a narrowed constraint.
- **A `NOT VALID` `NOT NULL` (PostgreSQL 18) is not `not_null`.** The column is
  recorded as nullable and the constraint is listed among the checks, unvalidated.
- **A domain's `NOT NULL` is no longer listed as one of its checks** on
  PostgreSQL 17 and later, so a catalog is the same on every major.
- **`strangler_*` objects are the strangle's on both sides:** drift skips them
  in the locked catalog as well as the live one, and `capture` leaves them out
  of `schema.sql`.
- **A 16-bit packed-key part raises in SQL when the value does not fit**, as
  the Elixir encoder does, rather than wrapping onto another key.
- **Generated SQL quotes a legacy column that is not a lowercase identifier**
  (`"effectiveDate"`), which PostgreSQL would otherwise fold to lowercase.
- **gen.twin:** two foreign keys to one table get two relationship names,
  taken from their attributes, and an unparsed `CHECK` is quoted in a note
  wrapped at 72 characters.
- The catalog moduledoc lists what drift cannot see.

### Changes

- **Ledger row images come from the twin's columns**
  (`AshStrangler.Sql.Ledger.image_columns/1`), not `to_jsonb(OLD/NEW)`, so a
  column the twin does not declare is no longer written to
  `legacy_change_events`. V-LEDGER refuses a ledger whose image would include a
  declared secret.
- **Trigger failure isolation:** the ledger's insert and wake, and the notify
  trigger's `pg_notify`, run in a savepoint. A failure, such as a dropped
  ledger table, raises a `WARNING`, and the legacy write commits.
- **Drift compares an IN-list `CHECK` on its value set:** a `CHECK` that is
  exactly `column IN (...)` no longer reports a change when only its text
  differs. A database built by migrations prints some IN lists (a varchar list
  cast to `text[]`) differently from the same constraint after a dump and
  reload, which is how the locked catalog is made.

## [0.4.0] - 2026-10-29

The single release containing shared rows, out-of-resource mappings, extension
stores, lifecycles over `collapse`, durable observations and the platform
conventions. Baseline tag `v0.1.0` remains the pre-expansion reference point.

### Features added in 0.4.0

- **Shared rows:** one resource over the live legacy relation and an owned
  extension table in the same PostgreSQL database and transaction. External
  Spark fragments (`use AshStrangler.Mapping, resource: ...`), the extension
  store, host/legacy key allocation, and a structural tenant derivation.
- **Lifecycles over `collapse`:** extension, refuse, lossy and derived answers
  for legacy-unrepresentable states; `AshStateMachine` is verified against the
  collapse, and the trigger carries the declared backward `set:`.
- **Observation beside materialisation:** a versioned envelope projected from
  the ledger's old/new images; repeatable-read baseline; per-consumer receipts,
  retry/quarantine/replay; joined-read invalidations; transaction-local
  correlation; the `AshStrangler.Observer` behaviour and generated Oban worker.
- **Platform conventions:** provenance in the extension store, archival
  mapped-or-refused, AshEvents replay refused on shared rows, and a read-only
  events-bridge resource that keeps action events distinct from observations.

### Breaking changes:

- **The mapping DSL is typed.** The transform inside a mapping was a raw SQL
  string in `from:`, with a *separately hand-written* inverse in `to:`/`into:`
  that nothing compared to it. One transform was consequently represented six
  times — forward string, backward string, trigger body, reverse-view body, a
  regex-guessed lineage, and a third mini-language in the reconciler's
  `normalize:` — with nothing relating any of them to any other.

  That let a wrong inverse ship, in this package's own fixtures: legacy `state`
  ranged over `passive | pending | active | suspended | deleted`, the forward
  direction sent every non-`active` value to `1`, and the backward direction sent
  `1` to `'suspended'`. Measured on PostgreSQL 17.10, a single `UPDATE` through
  the view assigning **only the email** rewrote three of five lifecycle states.
  No error, correct row count. All nine verifiers passed, because the one that
  claimed to check reversibility only checked that `to:` and `into:` were
  *present*.

  The replacement is `Ash.Expr` over a generated legacy **twin** resource, plus a
  closed grammar of invertible combinators from which both directions are derived.
  It is a clean break rather than a deprecation, and the reasoning is in
  `documentation/topics/the-transform-layer.md` §11 — the short version being that
  desugaring `from: "sql"` to `expr(fragment("sql"))` would classify every v1
  mapping *opaque*, which is the one tier that can be neither proven, inverted,
  tiered nor drawn, so the compatibility path would have bought nothing while
  keeping all six representations alive.

  Removed: `map`'s positional column and its `from:` (string), `to:`, `into:`,
  `cast:`, `from_zone:` and `writable?`; `constant`'s SQL string; the `index`
  entity; the `join` entity; `source "relation"` as a string, and `source`'s
  `as:`. A resource written against 0.1 does not compile, and the error names its
  replacement.

- **Derived-key creates that send an id cannot use `writes: :auto`.** An
  auto-updatable view rejects a value for its expression-backed id column.
  `VerifyKeyAllocation` now refuses that shape. Migration: set `writes:
  :triggers` so the legacy sequence allocates and the trigger re-reads the
  derived id, or make the primary key non-writable with no default so the
  create omits the id and PostgreSQL can allocate it through the view. The
  latter is measured working; host-created rows that need to choose their own
  id use `strategy: :identity`.

- **Partial collapse `set:` clauses now hold omitted columns.** They used to
  write NULL for a column omitted by a state; they now preserve the stored
  value on UPDATE and use the `:otherwise` state's value on INSERT. This is
  required for the handoff lifecycle, where `:archived` stamps `archived`
  without changing `processed`/`verified`. Migration: review every `set:` that
  relied on omission meaning NULL and write `column: nil` explicitly.

- **Security dependency floors.** Ash now requires at least `3.37.2` and
  AshPostgres at least `2.15.2`, which contain upstream fixes for tenant-scope
  bypasses in upserts and relationship loading. Migration: run
  `mix deps.update ash ash_postgres`; projects pinned below these versions must
  raise their constraints.

### Bug Fixes:

- **The ledger follows the host's owned schema instead of `public`.** The
  `legacy_change_events` table, its index and the ledger trigger function were
  written as `"public".…` literals, so a host migrating into its own schema
  still got a ledger in `public`. They are now unqualified and land in the
  migrating session's `current_schema()`, and the function is created with
  `SET search_path FROM CURRENT` so the trigger keeps inserting there from the
  legacy application's session. A host on the default layout still gets
  `public`. An existing deployment keeps its table where it is: no migration
  moves it, and the unqualified reads find it through `search_path`.

- **`ledger?` remains valid in `:read_from_new`.** The v0.1 verifier refused
  it because the legacy name is a reverse view, but the trigger now follows
  the authoritative owned table (the view's source) while any compatibility
  writer remains. Legacy writes through the reverse view fire no Ash notifier;
  the claim that Ash's own events cover writes past cutover is true only if
  every writer goes through Ash. `Sql.Notify` remains refused there because
  PostgreSQL rejects row-level triggers on views.

### Features:

- **The legacy relation is a resource.** `mix ash_strangler.gen.twin` introspects
  a legacy relation into a private, read-only, `migrate? false` Ash resource, and
  `source` takes that module. This is what makes `expr(first_name)` resolve to a
  typed column, and it collapsed four DSL constructs into things Ash already has:
  `cast:` is derived by comparing the twin's column type to the target attribute's,
  `index` is an `identity`, `join`/`on:` is a relationship, and the diagram's
  column-guessing regex is a fact. Reading `CHECK (col IN (...))` into a `one_of`
  constraint is what makes the totality obligations decidable at compile time.

- **A closed combinator grammar** — `AshStrangler.Lens`. Total bijections
  (`map from: :column`, a derived cast, `zone:`, `negate`, `affine`, `decode`),
  partial isomorphisms needing exactly one declared datum (`coalesce`, `concat`,
  `collapse`), and one opaque tier reached through `fragment(...)`. Both
  directions come from one declaration, so they cannot disagree.

  `collapse` is the case 0.1 could not express at all: four legacy columns and one
  attribute, where each clause carries a forward guard *and* the backward
  assignment. Because `set:` names every column the table touches, the reverse is
  total and canonical by construction. `touch()` marks the one deliberate loss.

- **Proof obligations, decided by finite-domain enumeration** —
  `AshStrangler.Obligations`. `GetTotal`, `PutTotal`, `PutGet`, `GetPut`, DMN
  completeness, masked rules, non-overlap, surjectivity, linearity, type agreement
  and redundancy, each reported as a **counterexample** rather than a verdict.
  Where an obligation cannot be decided — an unbounded value space, a `fragment`
  that cannot be evaluated in the BEAM — the same obligation is re-emitted as SQL
  and `mix ash_strangler.check` measures it against the real legacy data. Proven,
  or measured; never asserted.

  `writable?` is gone as a declaration: writability is derived from whether a
  reverse can be constructed, `read_only?: true` is an explicit opt-out that still
  requires `because:`, and a `because:` without one is refused.

- **Mechanism tiering** — `AshStrangler.Mechanism`. PostgreSQL's `CREATE VIEW`
  updatability rule is per **column**, so a view may hold a mix of updatable and
  read-only columns and a computed column errors only if something assigns to it.
  Measured on 17.10: such a view keeps upserts, `RETURNING` and
  `WITH CHECK OPTION` with no triggers at all. So each column is classified
  separately and the weakest mechanism that works is chosen, where 0.1 charged
  `INSTEAD OF` triggers to the whole resource for any writable computed mapping.

  `:generated` and `:base_trigger` are classified but not emitted, because both
  need `ALTER TABLE` on a relation this package does not own;
  `mix ash_strangler.check` reports both the ideal tier and the emitted one so the
  gap is a decision rather than a surprise.

- **One printer** — `AshStrangler.Sql.Printer`. The view, the triggers, the
  reverse view, the expression index, the reconciler and the check task all render
  through it, where they previously used five different string paths. The
  reference frame is a parameter, which is what replaced both
  `String.replace(to, "$NEW.", …)` sites and the `$NEW.` sigil authors had to type.
  All SQL literal escaping is one function, property-tested against PostgreSQL as
  a differential oracle.

- **Lineage as a model** — `AshStrangler.Lineage`, with Mermaid and OpenLineage as
  exporters. The diagram notation is now a projection of
  `AshStrangler.Lens.classify/1` rather than a second language invented to
  describe the first, and the "source columns not resolved" node is not
  expressible: lineage is read off an expression that was constructed rather than
  guessed out of a string. That regex had two consumers, and the second one
  degraded a failure to `[]`, so a column it could not parse vanished silently
  from every entity-relationship diagram the application drew.

- `unmapped [...], as: :default` is implemented. It was a documented option that
  raised *"not yet implemented"*, because nothing turned an Ash default into a SQL
  literal. A default that is a zero-arity function is refused rather than called:
  evaluating it would freeze one instant into the view definition.

- `on_update: :full_row | :changed_columns`, because `INSTEAD OF UPDATE` forbids a
  column list *and* forbids `WHEN` and `NEW` arrives fully populated, so nothing
  distinguishes "absent from the `SET` clause" from "set to its current value".
  There is no third option that is right, only a documented choice.

### Features:

- **The change ledger** — `ledger? true` beside `notify? true` on a source
  records every legacy write durably and drains it. One trigger on the legacy
  relation, in the legacy write's own transaction, inserts an event into a
  shared `legacy_change_events` table (full row before/after as jsonb, changed
  columns, `txid_current()`, the mapped primary key) and then notifies
  `wake:<event id>` — the wake replaces the JSON envelope on a ledger source,
  because the consumer of a ledger write is the drain, which re-reads the
  durable row anyway.

  `notify?` alone is at-most-once: a listener that is down misses writes with
  nothing to recover from. The ledger flips the guarantee to **at-least-once**
  — the event commits with the legacy write or not at all — at the price every
  synchronous audit trigger pays: the legacy application's write path now
  depends on the ledger's health. One ledger table serves every relation, keyed
  by `source_schema`/`source_table`, and the trigger names derive from
  `schema.table`, so resources mapping the same twin share it by construction.

  The table ships as plain DDL and stays plain: no Ash resource over it, on
  purpose. The drain policy — which events matter, who acts, what happens on
  failure — is host code, and the package generates its skeleton instead.

- **`mix ash_strangler.gen.ingester MyApp.Resource`** generates that skeleton
  into the host's `lib/`: an ingestion module performing ordinary Ash actions
  with `actor:` from a `resolve_actor/1` stub (`{:ok, actor} | :unattributed`)
  and `metadata:` carrying the source envelope, plus an idempotent Oban worker
  draining the ledger by cursor (`WHERE processed_at IS NULL ... FOR UPDATE
  SKIP LOCKED`, `processed_at` marked on success). The wake nudges the worker
  through `config :ash_strangler, ledger_drain: {Worker, :nudge}`; the periodic
  cron sweep documented in the worker's moduledoc is the recovery net for
  missed wakes. The insert/update branch of the ingestion raises rather than
  guessing which legacy column becomes which action input — the one fact no
  generator can derive.

- `mix ash_strangler.check` reports the unprocessed ledger backlog per relation
  when any mapped source carries `ledger? true`. A backlog is not a failure —
  it is the drain's pulse, and a number growing between sweeps is the early
  warning that it has stopped keeping up.

### Features (0.1):

- `AshStrangler.Resource`, a Spark DSL extension for describing how an Ash
  resource maps onto a pre-existing ("legacy") Postgres schema: the source
  table, per-attribute column mappings with optional casts, constants,
  deliberately unmapped columns, and the migration `phase` the resource is
  currently in.

- Verification for strangler-fig migrations onto legacy Postgres. A set of
  Spark verifiers refuses to compile a mapping that cannot hold up in
  production, rather than letting it fail at runtime — complete mapping,
  identities backed by real legacy indexes, no upserts against a mapping that
  cannot support them, legal phase transitions, timestamp zone agreement, and
  reversibility of every writable mapping.

- Generation of the compatibility view for the `:read_from_legacy` phase, so
  the Ash resource reads through a view over the legacy table instead of
  requiring the data to move first.

- Generation of `INSTEAD OF` triggers for the `:dual_write` phase, so writes
  through the compatibility view land in the legacy schema. `from_zone` became
  required for timestamp mappings as part of this — the trigger has to write an
  unambiguous value.

- Elixir-side key derivation (`AshStrangler.KeyDerivation`), covering the legacy
  key shapes that do not map onto an Ash primary key directly.

- `mix ash_strangler.check`, a pre-flight task that runs the verifiers over a
  set of resources without compiling a migration.

- Diagrams generated from the mapping, since it is already declared in one
  place and a picture maintained separately is a second description with
  nothing keeping it honest. `mix ash_strangler.gen.diagram` renders either a
  column-level `AshStrangler.Diagram.Mapping` per resource — legacy columns,
  the transformations between, and one edge per mapping carrying its cast, its
  writability and its `because:` — or an `AshStrangler.Diagram.Overview` of
  which relations feed which resources, which is the one that stays readable
  for a whole application. Plain 1:1 mappings collapse into a single node by
  default, because a rename is not a transformation and a dozen of them drawn
  out buries the ones that are; `--verbose` expands them.

- `AshStrangler.Resource` now implements `AshDiagram.Data.Extension`, so a
  strangled resource carries its legacy source into any entity-relationship
  diagram drawn of the application — including those produced by
  `mix ash.generate_resource_diagrams` and Clarity, neither of which knows this
  package exists. A Clarity content provider surfaces the mapping directly.

- `:ash_diagram` moved from a dev-only dependency to an optional one, so
  consumers can reach the diagram modules. They are guarded with
  `Code.ensure_compiled/1` and are simply not compiled without it.

### Fixed:

- HexDocs rendered every Mermaid diagram in the documentation as raw source.
  ex_doc has no built-in Mermaid support; the renderer script it documents is
  now injected via `before_closing_body_tag`.

### Testing:

- A round-trip property harness backed by a real Postgres server: a legacy
  fixture schema, generators that exercise the cases where `citext` folding,
  whitespace, and collation actually change the answer, and properties that read
  values back through the generated view.

- **Round-tripping is checked over the *legacy* value space.** The property that
  should have caught the corruption above generated
  `state_code <- member_of([0, 1])` — the one value set on which the broken
  mapping *is* a bijection — and its legacy-row helper never set `state`, so every
  row in the entire suite carried the column default `'active'`. It now generates
  over `passive | pending | active | suspended | deleted` and asserts that writing
  only the email leaves the lifecycle alone. Run against the v1 mapping before
  being ported, it failed on the first shrink with `passive` becoming `suspended`.

  The rule that follows, and that the whole design is built around: the legacy
  value space is the only one containing rows the tool did not create.

- `AshStrangler.MechanismTest` measures the tiering claim rather than restating
  it: `pg_column_is_updatable` per column, an `UPDATE` of a plain column
  succeeding and of a computed one erroring with PostgreSQL's own message, and
  `INSERT … ON CONFLICT DO UPDATE … RETURNING` working on the insert *and* the
  conflict — against the same legacy table whose trigger-backed sibling view
  rejects the identical statement.

- `AshStrangler.ObligationsTest` writes out a mapping that violates each
  obligation and asserts it is refused. Two spellings of that assertion do not
  work and both look like they should: Spark verifiers run post-compile, so
  `assert_raise` around `defmodule` catches nothing, and `Code.compile_string/1`
  emits the `DslError` as a compiler *warning* rather than raising it into the
  caller. The tests run the verifiers themselves over `spark_dsl_config/0`.

### Chores:

- Adopted REUSE/SPDX license headers across the repository.
