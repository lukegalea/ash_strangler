<!--
SPDX-FileCopyrightText: 2026 Luke Galea

SPDX-License-Identifier: MIT
-->

# Union sources

A resource sometimes has more than one legacy source, and rows the legacy
systems never had. A clinic merged two practices: each has its own visits
table, and the new system adds visits of its own. `AshStrangler.Union` presents
all of it as one relation, a view over

- one or more **legacy branches**, each a twin with its own phase, and
- one **owned branch**, a table the union creates for rows that exist only in
  the new system.

```elixir
defmodule Clinic.Visits do
  use AshStrangler.Union

  union do
    schema "clinic"
    view "visits"

    column :patient, :string, null?: false
    column :visited_on, :date
    column :notes, :string

    legacy :north do
      twin Clinic.Legacy.NorthVisits
      phase :read_from_legacy
      refused_because "the north system writes these rows until its cutover"
      key :id, strategy: {:uuid_v5, namespace: "6b1e0c1e-7a54-5d8e-9b1a-3f6f1c9d2a10"}
      map :patient, from: :patient_name
      map :visited_on, from: :seen_on
      unmapped [:notes], because: "the north system keeps no notes"
    end

    legacy :south do
      twin Clinic.Legacy.SouthVisits
      phase :dual_write
      refused_because "the south system writes these rows until its cutover"
      key :id, strategy: {:uuid_v5, namespace: "0a1b2c3d-4e5f-5a6b-8c7d-9e0f1a2b3c4d"}
      map :patient, from: :name
      map :visited_on, from: :date
      map :notes, from: :remarks
    end

    owned :native
  end
end
```

List the module under `config :ash_strangler, unions: [Clinic.Visits]` and
`mix ash_strangler.gen.migration` generates it with everything else. Point an
Ash resource at the view with `migrate? false`. The resource does not carry a
`strangler` block: the view is its table.

## Showing part of a relation

A branch normally shows every row of its twin. A relation that holds several kinds of row
(a parties table with a `type` column, a table where a null tenant means "not ours") can be
split across branches, or limited to the rows this resource is about, with a `filter`:

```elixir
legacy :outside do
  twin Clinic.Legacy.Contacts
  phase :read_from_legacy
  refused_because "the legacy system writes these rows"
  filter expr(kind == "outside" and not is_nil(clinic_id))
  key :id, strategy: :identity
  ...
end
```

The filter is an expression over the twin's own columns, printed as the `WHERE` of the
branch's select. A row it excludes is in no branch of the view. The filter's columns count as
read by the union in an estate, and a filter over a column the twin lacks fails compilation.

## Two branches, one key

Sometimes one legacy entity reaches the view through either of two branches, depending on a
column of the row: a property held by an organization comes from its own table, and one held by
a single person comes through that person's link table. Both branches must give the property
the same id, so that references to it resolve and the id survives a move from one branch to the
other. Give both the same key kind and declare the sharing on each:

```elixir
legacy :held_by_organization do
  twin Estate.Legacy.Properties
  shares_key_with [:held_by_person]
  filter expr(not is_nil(organization_id))
  key :id, strategy: {:uuid_v8, Estate.Keys, :property}
  tenant_of :tenant, kind: {Estate.Keys, :organization}, from: :organization_id
  ...
end

legacy :held_by_person do
  twin Estate.Legacy.PersonProperties
  shares_key_with [:held_by_organization]
  filter expr(...)   # only properties with no organization, one row per property
  key :property_id, strategy: {:uuid_v8, Estate.Keys, :property}
  tenant_of :tenant, kind: {Estate.Keys, :person}, from: :person_id
  ...
end
```

The compiler accepts a shared namespace only when every branch of the group names every other.
A declaration on one side is refused, naming both branches, because it is a claim about both
branches' filters. A declaration that names the branch itself, a branch the union does not
have, or a branch whose key is in another namespace is refused too.

The filters are what keep the ids apart, and no schema can check them. The estate therefore
carries an error obligation per group, `key-disjoint:<view>:<a>+<b>` (branch names in order,
joined by `+`), a census of the distinct ids those branches put in the view and of how many
come from more than one of them. It must be 0: a collision is a key the view returns twice,
which a write cannot address. It reads the view, so it measures the branches still in it.

Tenant inversion needs nothing more: each branch's arm comes from its own `tenant_of` kind, so
a tenant id of one kind yields only the arms of the branches whose tenant is that kind.

## A column kept in a jsonb column

A legacy table sometimes keeps a value as one key of a jsonb column: the nurse who saw a visit
in `metadata.nurseId`, the rooms it used in `metadata.roomIds`. `json_key` maps a column to one
key:

```elixir
legacy :south do
  ...
  json_key :nurse, from: :metadata, key: "nurseId", kind: {Clinic.Keys, :nurse}
  json_key :rooms, from: :metadata, key: "roomIds", kind: {Clinic.Keys, :room}, list?: true
  json_key :label, from: :metadata, key: "label", type: :text
end
```

It reads behind the guards an `element` source uses (`AshStrangler.Sql.Json`): `type: :integer`
(the default) takes a JSON number with an integer value in range, `:text` a JSON string, and
anything else reads NULL, never cast (`12.5`, `1e10`, `"12"`). `kind:` packs the integer as a key
of a one-part kind, whose width sets the range. With `list?: true` the key holds an array, read in
order: an element of another JSON type is dropped, a number the guard refuses is a NULL element
(it still counts), and anything but an array is the empty array.

At `:dual_write` the branch writes the key back:

- an insert through the branch (`insert_through`) merges the supplied keys into the jsonb
  column's legacy default and writes the result in the legacy INSERT itself, one statement, so
  every other key the default holds stays and the legacy triggers see one insert. A NULL or JSON
  null default takes the keys as a new object; a default that is neither refuses the insert,
  naming the column. A NULL column writes no key, and with none supplied the column keeps its
  default, so a NOT NULL column with no default needs a key. A generated jsonb column refuses
  every insert through the branch, naming the column. A packed key is decoded before the legacy
  row is written;
- an update sets only the keys whose column changed, on the stored object, so every other key
  stays, a concurrent commit to one included; a NULL removes the key. A stored value that is
  neither NULL nor a JSON object refuses the update, naming the column. So does a `list?: true`
  key whose stored value the column does not read whole: not an array, or an array holding an
  element the read drops or reads as NULL. Writing the list would erase what the reader never
  saw. The update locks the legacy row before these checks, so a value committed while it waits
  is checked, not replaced.

A packed key decodes to its legacy integer, and a uuid that is not a key of the kind fails with
`not a key of this kind`. A NULL list element has no legacy value to write, so it is refused. On
a `:dual_write` branch the compiler holds each key to one `json_key`, and refuses a plain `map`
of a jsonb column whose keys a `json_key` writes. `lens_kinds/2` reports the column as an
`:expression`.

## A state the legacy table cannot hold

A host's state machine often runs over a column the legacy table encodes in a few flags: a visit is
`booked`, `seen` or `cancelled` from `seen_at` and `cancelled_at`, while the host also has a
`triaged` the legacy table has no encoding for. A `map` expression reads the flags, but it cannot
be written, and it cannot read the extension table. A `collapse` is the same decision table a
`strangler.source` takes (`documentation/topics/state-machines-over-collapse.md`), on the branch:

```elixir
legacy :south do
  ...
  extension [:notes]

  collapse :status do
    state :triaged, representation: {:extension, :status_state}
    state :cancelled, when: expr(not is_nil(cancelled_at)), derived: true
    state :seen, when: expr(not is_nil(seen_at)), set: [seen_at: expr(now())]
    state :booked, when: :otherwise, set: [seen_at: nil]
  end
end
```

The view reads an extension state first, from a column of the extension table (`status_state`,
typed as the column it holds), then the `when:` guards over the twin's columns in order, then
`:otherwise`. A row no write has put in an extension state reads what the same guards read as a
`map` expression. An extension state needs the branch's `extension` block.

At `:dual_write`, an insert through the branch and an update that changes the column write it back,
and an update that leaves it alone writes nothing:

- an extension state is stored in the extension table, and the legacy columns are held: an update
  keeps their stored values, and an insert takes the branch's `insert_through` constants, else
  the `:otherwise` clause's `set:`;
- a legacy-encoded state writes its `set:` columns, over any `insert_through` constant, holds the
  ones it leaves out as an extension state does, and clears the extension state, which is
  storage, not history. A write is not re-checked: the row reads back whatever the guards give
  over the stored columns, as for a shared-row collapse, so a clause's `set:` should name every
  column its own guard reads;
- a `{:refuse, reason: ...}` state, a `derived:` state, a value no state answers and an update
  to NULL are refused with `BranchWriteRefused`, so a write never falls through to the
  fallback's `set:`; a `{:lossy, to:, loss:}` state writes the `set:` of its `to:` state's
  clause that has one.

An insert that leaves the column NULL does not supply it: the legacy row takes the
`insert_through` constants, else the `:otherwise` clause's `set:`, and no extension state is
stored. The compiler refuses an `insert_through` that leaves a legacy column the collapse touches
with neither: name it in one of them (`seen_at: nil` for NULL).

A value may be declared twice only as an extension state followed by a legacy-encoded clause (a
`when:` guard or `:otherwise`, with a `set:`): the read takes the extension state first, and a
write takes the extension state. The compiler refuses any other repeat, whose later clause would
never take effect. Values are compared as text, as the trigger compares them, so `:live` and
`"live"` are one value. An update never assigns a legacy column every clause that takes a write
holds. On a `:dual_write` branch the compiler refuses a legacy column that a `collapse` writes and
another mapping writes too. On any branch it refuses a `touch()` in a `set:`, and a `set:` column
that forms the row's key: the legacy table allocates the key, and the trigger finds the row by it.
`lens_kinds/2` reports the column as an `:expression`.

## What is generated

In order: the owned table (`"<view>_owned"` unless `owned` names one), a key
index per legacy branch, the view, and `INSTEAD OF` insert, update and delete
triggers. Every statement is one idempotent SQL command, like the rest of the
package.

The view has the key, `__branch` (the branch's name for each row), then the
declared columns. Each branch casts each column to its declared type, so
branches with different legacy types still union. Keys of different branches
must not collide: each branch derives its own with `uuid_v5` (its own
namespace) or `uuid_v8` (its own kind), and the compiler refuses two branches
that share one unless both declare it (see "Two branches, one key" below). The
owned table's keys default to `gen_random_uuid()`.

A union with a `tenant` column has one more hidden column per part of the
tenant key, `__tenant_p0`, `__tenant_p1`, ..., last in the view: the legacy
integers themselves, uncast (`NULL` on the owned branch). See "Tenant reads that
use the legacy index" below.

## Writes

| Write | `:read_from_legacy` | `:dual_write` |
|---|---|---|
| insert | owned branch | owned branch |
| insert naming a legacy branch | refused | into the legacy table when the branch declares `insert_through`; refused otherwise |
| update or delete of an owned row | owned table | owned table |
| update or delete of a legacy row | refused with `refused_because` | carried to the legacy table |

Insert lands in the owned branch by default, and the trigger returns the row it
stored, so `RETURNING` carries the key and every default. In `:dual_write`, an
update writes the columns the branch renames (`map :x, from: :column`), the keys
of its `json_key` columns and its `collapse` columns (see above), and refuses a changed column that has no legacy column
behind it (an expression, a constant or an unmapped column), and one read from a
legacy column that forms the key. Each value is cast to the legacy column's own
type. Only a column whose value differs from the
view row the statement scanned is assigned (`col = CASE WHEN NEW.x IS DISTINCT FROM OLD.x THEN ... ELSE col END`),
so a legacy commit that lands between the scan and the trigger is kept for every column the statement did not
change; an extension upsert likewise overwrites only its changed columns. Writing a column back to the value it
showed is indistinguishable from not writing it. Two columns mapped from
one legacy column are refused at compile time on a `:dual_write` branch: map all
but one with `from: expr(column)`. Updating a key is refused, and so is an
insert whose supplied key is already in the view.

An insert naming a legacy branch (`__branch = '<branch>'`) is refused, unless
the branch is at `:dual_write` and declares `insert_through`. Naming the branch
is the host's per-row choice; nothing else changes. The legacy table allocates
its own key (whatever default its schema carries — the route writes no key
column), the trigger inserts the legacy row with the branch's plain `map`
columns, its `collapse` columns and the `set:` constants, merges its `json_key`
columns into the jsonb column's default, upserts `extension` columns
into the extension
table under the key the new row derives, and returns the view row of that key:
`RETURNING` carries the key and every default, with `__branch` naming the legacy
branch. A supplied value for a column the insert cannot write — an expression, a
constant or an unmapped column, a `not_written_back` column, a column a `set:`
constant claims, a column read from a legacy column that forms the key, or the
key itself — is refused with the same `BranchWriteRefused` as any refusal,
naming the column, unless the branch names it in `read_back`, which it can for
a column the branch reads from its twin (not the key, a constant, an unmapped
column, a column read from a legacy column that forms the key, or a column read
from a legacy column a `set:` constant fills).

A column the branch reads by an expression has no reverse, and the library does
not invent one: a tenant read through a lookup (`map :site, from:
expr(fragment("(SELECT s.code FROM south.sites s WHERE s.id = ?)", site_id))`)
cannot be inverted when the lookup is not unique. An insert that must carry such
a value derives the legacy columns from it instead, and has the new row prove it:

```elixir
insert_through because: "the south system files each visit under its site",
  set: [site_id: expr(fragment("(SELECT s.id FROM south.sites s WHERE s.code = ?)", site))],
  read_back: [:site]
```

A `set:` expression is a backward-side derivation, as in a `collapse` clause's
`set:`: it reads the incoming view row (`NEW."site"`), is cast to the legacy
column's type, and makes no invertibility claim. It may read only a column the
insert writes, stores in the extension table or names in `read_back`; the
compiler refuses any other, which reads NULL on an insert. A `read_back` column is
accepted when supplied and refused when NULL. After the legacy row and its
extension row are written, the insert is refused, naming the column, unless the
view row of the new key reads the supplied value back, so a derivation that
finds no row, or another row, leaves no legacy row behind. `read_back` has no
effect on an update: an update of the column does what it always does, refused
for an expression column and written for a plain one.

### Write-through rules of a `:dual_write` branch

Five declarations on a `legacy` branch (and one on the union) say what a write does when the
legacy table cannot take it as is:

- `not_written_back [:a, :b], because: "..."`: the update drops these columns (no guard, no `SET`),
  so a changed value is accepted and the row keeps reading the legacy value. It is how a column the
  legacy side stamps itself (a modified-on, a version) survives an Ash update. A dropped column does
  not count as a writer in the shared-source check, so two columns mapped from one legacy column are
  accepted when all but one are `not_written_back`. Refused on the owned branch, on a column that is
  not declared, and on an extension column. No effect in `:read_from_legacy`.
- `extension [:a]`: the columns live in `"<schema>"."<view>_extension"`, keyed by the union key and
  typed as the declared column. The branch's select `LEFT JOIN`s it (no row reads `NULL`, there is
  no default); an update upserts the changed columns into it and writes nothing to the legacy table
  for them; the owned branch stores them in its own table as before.
- `refuse_delete because: "..."`: at `:dual_write` a delete of the branch's rows raises the same
  `BranchWriteRefused` instead of deleting the legacy row, for a legacy side that archives.
- `insert_through because: "..."`: at `:dual_write`, an insert naming the branch lands in the
  legacy table (see Writes above). `insert_through [:a], because: "..."` narrows the written
  columns to the named ones; `set: [processed: true, verified: false]` gives legacy columns a
  constant on every insert, or an `expr(...)` derivation over the incoming row (the columns are
  the twin's, and need not be view columns); `read_back: [:a]` names the view columns the insert
  accepts and checks on the new row. Refused on a branch that is not at `:dual_write`, on the
  owned branch, on a `set:` column the twin lacks or types incompatibly, on a `set:` expression
  that reads a column the union does not declare, the key, or a column the insert neither writes,
  stores in the extension table nor names in `read_back`, on a named column the insert cannot
  write, and on a `read_back` column that is not declared, is the key, is an extension column, is
  one the insert writes, is one the branch leaves unmapped or gives a constant, or is read from a
  legacy column that forms the key or that a `set:` constant fills.
- `security_definer true` on the union: the trigger functions are `SECURITY DEFINER SET search_path =
  pg_catalog`, so a role needs privileges on the view only. Every relation the triggers name is
  schema-qualified, so each twin must declare a schema, and `uuid_generate_v5` is qualified with
  `functions_schema` (default `"public"`).

Writes of derived rows are not part of unions. A `json_key` column is written back as one key of
its jsonb column (see "A column kept in a jsonb column" above).

`AshStrangler.Migration.render_move/2` renders the migration for a union that is already installed:
extension tables (`IF NOT EXISTS`), `CREATE OR REPLACE VIEW` and `CREATE OR REPLACE FUNCTION`, and
`ADD COLUMN IF NOT EXISTS` for new extension columns, no owned table and no trigger. Declaring or
removing an `insert_through` is the same move: the function bodies change, no trigger does. It refuses a changed view column list (a rename, removal or
reorder); that needs the written `DROP VIEW` of `documentation/topics/phases.md`, "Changing a
view's shape, in any phase". Appended columns pass.

A refusal is an `AshStrangler.Error.BranchWriteRefused` carrying the branch,
phase, operation and the declared reason. The triggers raise it in the
`ash_error:` form AshPostgres turns back into the exception, so an Ash action
over the view returns it inside `Ash.Error.Invalid`.

A branch in `:read_from_new` or `:decommissioned` has left the view: its rows
are expected to be in the owned table already (the backfill is the host's), and
the estate check below holds the cutover to that.

## Concurrency

A branch's phase is compiled into the trigger functions, so changing it is
`CREATE OR REPLACE FUNCTION`: transactional DDL that does not block writers.

- A write whose trigger fires before the change commits runs under the old
  phase and completes. One that fires after it runs under the new phase, even if
  its transaction began earlier.
- An insert naming a branch with no `insert_through` never reads a phase, so an
  insert racing a phase change succeeds in the owned branch. A route declared
  with `insert_through` is compiled into the insert function like a phase:
  declaring or removing one is a `CREATE OR REPLACE FUNCTION`, transactional DDL
  that does not block writers.
- Two concurrent owned inserts do not interact. Two inserts of the same
  supplied key conflict on the owned table's primary key; the second waits for
  the first to finish and then fails with `unique_violation` (`23505`).
- Regenerating the whole migration also replaces the view, which needs a lock on
  it and so waits for in-flight statements; apply only the function statements
  when moving a branch between `:read_from_legacy` and `:dual_write`. When the view's
  column list changed shape the migration drops and re-creates the view and its
  triggers, which blocks writers until it commits.

## What a host verifier can read

`AshStrangler.Union.Info` reports the declarations, and `lens_kinds/2` the lens
of every column on a branch: `:column`, `:expression`, `:constant`, `:null`,
`:owned`, or `:key`. `twin_derived?/1` is true for the kinds that read the twin
(`:column`, `:expression`, `:key`). A host check that a dimension is
always derived from the twin on every legacy branch reads exactly this, and
`phase/2`, `resource_phase/1` and `live_branches/1` give the phases.

## Tenant reads that use the legacy index

`tenant = $1` on a union evaluates the packing expression for every legacy row.
Where you cannot add an expression index to the legacy tables, that is a
sequential scan. The packing is a bijection, so `AshStrangler.Inversion` decodes
`$1` once, in Elixir, and compares the hidden `__tenant_p<i>` columns instead.
The planner pushes that into each branch of the `UNION ALL`, where it meets the
index the legacy table already has on those columns.

    AshStrangler.Inversion.where_sql(MyApp.Visits, tenant_id)
    #=> (("__branch" = 'north' AND "__tenant_p0" = 7) OR ("__branch" = 'native' AND "tenant" = '...'))

    Ash.Query.filter(query, ^AshStrangler.Inversion.filter(MyApp.Visits, MyApp.Visit, tenant_id))

`filter/3` needs the resource to declare `__branch` and `__tenant_p<i>` as
attributes. Each arm names its branch with a constant, so the other branches'
arms disappear from each subquery. The owned branch keeps the original
predicate. A branch whose key kind does not decode `$1` gets no arm. Give a tenant
part the same integer type on every branch: if they differ the view widens the
column and the narrower branch is cast, which hides its index. Derived views are
not inverted: a `DISTINCT ON` sits between the predicate and the table.

## The estate check E8

List the union in an estate's `resources` and its branches claim the twin
columns they read (and write, in `:dual_write`). `AshStrangler.Estate.Phases`
then checks, for every strangled resource and every legacy branch at
`:read_from_new` or `:decommissioned`:

- **the carry rule**: every column of its relation is mapped by it, or declared
  `carried` or `dead`. A column left `deferred` or `legacy_only`, or a relation
  declared so as a whole, blocks the move, and the problem names it.
- **the lattice rule**: a relation a branch has decommissioned is read by no
  other resource or union.

A resource below `:read_from_new` is not held to the carry rule, so `deferred`
and `legacy_only` keep meaning "not needed yet".

## What this does not do

- A branch at `:dual_write` inserts into its legacy table only when it declares
  `insert_through`. Absent that, an insert naming the branch is refused and
  inserts land in the owned branch.
- Derived rows (slots, jsonb elements, filters, synthesised values) and
  composite logical keys are not part of unions.
