<!--
SPDX-FileCopyrightText: 2026 Luke Galea

SPDX-License-Identifier: MIT
-->

# Facades

A facade is an Ash resource with no storage of its own
(`data_layer: Ash.DataLayer.Simple`) that gives a different vocabulary to the
rows of one **source** resource. It reads by calling the source's read action
*as the caller*, and each write runs one named source action *as the caller*.
It declares no rule about who may see or change anything — the source's
policies and field policies decide, because every fact keeps one record, on
the source. The one rule it does state is a floor on authorization: the
facade's domain may not resolve a laxer `authorize` setting than the source's
domain, because the authorization the facade's domain resolves is what
reaches the source.

Where a strangled resource moves rows out of a legacy relation, a facade moves
*words*: the same rows, named the way one consumer already speaks. A task
source speaks of `status`; the work-tracking view of it speaks of `state`.

```elixir
defmodule MyApp.WorkItem do
  use Ash.Resource,
    domain: MyApp.Domain,
    data_layer: Ash.DataLayer.Simple,
    extensions: [AshStrangler.Facade]

  attributes do
    attribute :id, :uuid, primary_key?: true, allow_nil?: false, public?: true
    attribute :title, :string, public?: true
    attribute :state, :atom, public?: true, constraints: [one_of: [:new, :finished]]
    attribute :effort_minutes, :integer, public?: true
    attribute :licence_number, :string, public?: true, sensitive?: true
  end

  facade do
    source MyApp.Task            # the row source (an Ash resource)
    read_action :read            # the source's read action; default :read

    map :id, from: :id
    map :title, from: :name
    decode :state, from: :status, values: %{done: :finished}
    map :effort_minutes, from: :estimate_minutes
    map :licence_number, from: :number

    hide :internal_notes, because: "Not part of this vocabulary."
    defer :legacy_ref

    # Writes: each is a generic action on the facade that runs ONE named
    # source action.
    write :finish, via: :complete, sets: [state: :finished]              # by value
    write :set_estimate, via: :set_estimate, accepts: [:effort_minutes]  # by acceptance
  end
end
```

The mapping grammar is the strangler's: `map`, `decode`, `collapse`,
`coalesce`, `concat`, `negate`, `affine`, `constant` and `unmapped` are the
same entities (`AshStrangler.Dsl.mapping_entities/0`), so one lens describes a
view over Postgres and a facade over an Ash resource. `key` and `reference`
are absent on purpose — a facade reads a source that already holds its own
keys.

## What a read does

`AshStrangler.Facade.Read` calls the source's read action with the caller's
`actor`, `tenant`, `authorize?` and `as_of`. The whole `query.filter`
travels — the policy filter included — translated by
`AshStrangler.Translate.filter/3`; the sort by `Translate.sort/2`; `limit` and
`offset` are passed. A translation error is an error, never a dropped filter:
dropping one widens the result. A filter or a sort on a facade attribute whose
lens reads a source field the caller may not read is refused with an
`Ash.Error.Forbidden.ForbiddenField` naming the facade attribute: answered, a
filter on a withheld value comes back empty, or, for `is_nil/1` over a value
redacted to nil, with every row, and either reads as an answer. `Ash.read_one/2`
and `Ash.first/3` run the same read and are refused the same way. With the
grant, or with `authorize?: false`, they answer as before. Filters and sorts on a facade attribute whose
lens reads a calculation or aggregate load that calculation on the source
query first.

Each facade attribute is evaluated with `AshStrangler.Eval.forward/3` over the
row the source returned. The forward lens is deliberately **not** a source
calculation: Ash applies no field policy to a column an expression reads, so
computing there would bypass the source's decisions. A source value the caller
was refused becomes a `%Ash.ForbiddenField{}` named for the *facade*
attribute — and a value computed from one (`concat`, `decode`) is forbidden
too, never a computed value. A calculation or aggregate the caller loads on the
read over such an attribute is refused, naming both
(`AshStrangler.Facade.Preparations.RefuseWithheldLoads`): computed over the
facade record it would come back `nil`, which reads as an answer. The source row's primary key is kept as the
record's `:source` metadata.

Three limits are facts, not oversights:

- **Offset pagination only, and no count.** Ash reports no count for a manual
  read, and keyset cursors are not translated — the generated read declares
  offset pagination and refuses a count.
- **`as_of` is read-only on a facade.** Over a temporal source it is
  forwarded, and rows come back as of that instant; a facade has the time of
  its source, so it reaches a temporal resource through any number of
  facades (`AshStrangler.Facade.Info.temporal?/1`). Over a source with no
  time, a read that carries `as_of` is refused, never dropped. It is refused
  on every write, before anything runs.
- **No tenant, no read, no write.** A source with a multitenancy strategy refuses a
  tenant-less read or write — for a person and for a system actor alike. A `global?
  true` attribute-tenant source would otherwise read every tenant's rows.

## What a write does

`AshStrangler.Facade.Write`, behind each generated generic action:

1. `as_of` on the input is refused, naming `as_of`, before anything runs. A
   facade write takes effect now.
2. The source row is read as the caller, by primary key. No row, no write — a
   row the caller cannot read is a row that is not there.
3. The source action's input is built by putting values through the lens's
   reverse direction: for `accepts:` the argument value. Only the `accepts:`
   arguments the caller supplied are sent — one omitted is not sent at all,
   and the column it feeds keeps its stored value, while an argument
   supplied as `nil` is written as a `nil`. The write is an update of the row
   step 2 read, so a collapse state whose `set:` omits a column holds that
   column's stored value. A lens with no reverse refuses with its `because:`
   text, before the source action runs.
4. The source update action (`via:`) runs with the caller's `actor`, `tenant`
   and `authorize?`. The source's own validations and guard errors are
   returned as the source raised them.
5. The updated source row goes back through the forward lens — the same
   mapping a read uses, with the source calculations and aggregates the
   lenses read loaded first. No second source action runs to produce the
   return value.

Steps 2 to 5 run in one transaction over the source's data layer
(`Ash.transact/3`). An error after the source update — in a load, in the
mapping back, anywhere — rolls the update back, together with whatever the
source action wrote in its own transaction (an audit event, say), so a failed
write is never half-committed and a retry never writes twice. Over a data
layer that cannot transact (ETS, say) the steps run without one, as the
source's own actions do there. Inside a transaction the caller opened, a
failed write rolls that transaction back, as a failed source action would.

One write is one source action — counted, not assumed, by the tests. `sets:`
values are not passed as action input: the compile-time check proves the
source action itself sets the source attribute to that value (its own
`set_attribute` change, or a state machine's `transition_state`, or either
wrapped for replay by `ash_events`), so the source's guards see the row as it
is and its own change makes the change. A change with a `where:` runs on some
calls only, so it does not count: a write that relies on one is refused,
naming the action and the condition, because it would report success with the
value unchanged. `accepts:` values travel through the
lens and must reach the action as an input: in its `accept`, or as an
argument the action copies into that column with
`set_attribute(column, arg(name))` (without a `where:`), in which case the
value is passed as that argument.

## A route: one write over a value

A `route` is a generic action that takes the value of one facade attribute and
runs the `write` whose `sets:` gives the attribute that value:

```elixir
write :finish, via: :complete, sets: [state: :finished], accepts: [:note]
write :drop, via: :cancel, sets: [state: :dropped], accepts: [:reason]

route :set_state,
  attribute: :state,
  writes: [:finish, :drop],
  because: "A task is reopened by its owner, not through this vocabulary."
```

`set_state(id, state: :finished, note: "...")` runs `finish`, and so the
source's `:complete`. A value none of the named writes sets (`state: :new`) is
refused before the row is read and before any source action runs: an
`Ash.Error.Changes.InvalidAttribute` on the attribute, carrying the value,
whose message names both, quotes `because:` and lists the values the route
can set. The route takes every argument its writes accept; one the chosen
write does not accept is refused, not dropped. A route adds no source action:
each value it reaches is a `write`, checked like any other, so one call is
still one source action.

A route with no `writes:` refuses every value with its `because:`. Declare one
for an attribute a caller will try to set but that the vocabulary gives no
write, so the refusal says why (for example, that the source changes it only
through a governed action) instead of reporting a missing action.

## What the compiler refuses

The verifiers under `AshStrangler.Facade.Verifiers`:

- the source is an Ash resource carrying the named read action, and every
  `from:` names something the source has (a `Lens.over/3` failure, named);
- a `collapse` declares each value once, or as an `{:extension, _}` state
  followed by a legacy-encoded clause, and no `{:extension, _}` state below a
  `when:` guard: the rules `VerifyCollapseRepresentation` holds every
  collapse to across its clauses. A write takes the first clause of a value,
  so a later one would never take effect;
- the facade declares **no field policy, no `secured_fields`, no
  `extra_grants`** and no create, update or destroy action of its own; every
  read action it declares is the facade manual read. A facade has no security
  vocabulary: the source's is the only one;
- `sensitive?` is **inherited, never set**: a facade attribute's `sensitive?`
  equals "any source attribute, calculation or aggregate its lens reads is
  sensitive?", and a difference in either direction is refused;
- a facade attribute is **no more public than what its lens reads**: a
  `public? true` attribute over a private source attribute, calculation or
  aggregate is refused, naming both, since a public attribute is one a caller
  may filter and sort on through the public interfaces. A private attribute
  over a public field is allowed;
- each write names an existing **update** action of the source, names at
  least one of `sets:`/`accepts:`, writes only through lenses with a reverse,
  sets only what its source action really sets (a change with a `where:` does
  not count), and accepts only columns the action accepts. The facade's primary key is one attribute, because the
  action takes it as one `id` argument;
- each `route` names writes of the facade, each setting the routed attribute
  by value and no two to the same value, and gives its `because:`;
- the **estate** places every attribute of the source: exposed by a lens,
  `hide ... because:`, or `defer`. An unplaced attribute fails with its name;
  a `hide`/`defer` naming nothing, or a `hide` of an attribute a lens reads,
  fails too (`AshStrangler.Facade.Info.estate/1` reads the same result);
- the facade's **domain authorizes at least as strictly as its source's**:
  a facade reads and writes its source with the authorization its own domain
  resolved, so a facade in a domain that resolves `authorize :when_requested`
  over a source whose domain resolves `:by_default` is refused — through it,
  a call that asks for no authorization would reach the source unchecked
  where a direct call would not. A facade over a facade compares with the
  source facade's domain;
- `AshStrangler.Obligations.over/3` findings of severity **error** fail
  compilation, exactly as they do for a strangled mapping.

## Hops

`AshStrangler.Facade.Info.hops/1` returns the lineage chain from the facade
down, one `%AshStrangler.Facade.Hop{}` per hop: `kind` (`:facade`,
`:strangled` or `:owned`), the hop's `resource`, its `source`, its `dataset`
(the Postgres database, schema and table of the hop's rows — `nil` for a
facade, which has no storage), its `relation`, the hop's `mapping_version`, and its `edges`
(`AshStrangler.Lineage.Edge` structs, classified by the same code that draws a
strangled mapping). A facade over a facade adds a hop per facade; a strangled
source adds a hop hashed with `AshStrangler.MappingVersion.hash/1`; an owned
source ends the chain. A chain over a facade source is read hop by hop — no
hop trusts the description of the one above it.
`AshStrangler.Facade.Info.mapping_versions/1` is the same chain as a list of
versions, in hop order.

```elixir
AshStrangler.Facade.Info.hops(MyApp.WorkItemRow)
# [%Hop{kind: :facade, resource: MyApp.WorkItemRow, source: MyApp.WorkItem, ...},
#  %Hop{kind: :facade, resource: MyApp.WorkItem, source: MyApp.Task, ...},
#  %Hop{kind: :owned, resource: MyApp.Task, source: nil, ...}]
```

### A chain that starts below a facade

`AshStrangler.Facade.Hop.chain/1` also starts at a strangled resource or an
owned resource (one with a Postgres data layer and no strangler declaration).
The chain of such a resource is the tail of the chain of a facade over it:

```elixir
AshStrangler.Facade.Hop.chain(MyApp.LegacyUser)
# [%Hop{kind: :strangled, resource: MyApp.LegacyUser, ...}]
```

A module that is not a resource, a resource that is neither a facade nor
strangled nor Postgres-backed, and a Postgres resource whose declaration lacks
its repo or table (or declares an empty schema) return
`{:error, {:not_a_resource, term}}`, `{:error, {:no_hop_source, resource}}` and
`{:error, {:incomplete_relation, resource, gap}}`. A hop is never guessed.

### Relation and dataset

A hop's `dataset` reads the repo's configuration, so it names the host, port
and database of one deployment. Its `relation` is
`%{repo: module, schema: String.t(), table: String.t()}`, read from the
declarations alone (a schema the resource does not declare is `"public"`), so
it is the same on every machine and can be written to a file generated from
code. `AshStrangler.Facade.Hop.relation/1` returns it for one resource as
`{:ok, relation}`; a facade hop, which has no storage, carries `nil`.

## Where a value came from

With the optional `:ash_provenance` dependency,
`AshStrangler.Facade.Explain.value/3` answers where one facade value came from,
on that package's contract. It takes a facade record the caller has already
read, as the caller, and reads nothing itself, so what the caller may see is
what the answer may name.

```elixir
record = MyApp.Domain.get_work_item!(id, actor: actor, tenant: tenant)

%{steps: steps, gaps: gaps, antecedents: antecedents} =
  AshStrangler.Facade.Explain.value(record, :title,
    address: address_of_the_facade_value,
    source_type: "task"
  )
```

A value read through a lens has one `:was_derived_from` step for each source
attribute the lens reads, naming that source value by address, and the
facade's mapping version as the step's plan. A constant, a key or an unmapped
attribute has one `:was_generated_by` step. A read-only or non-invertible lens
is explained forward like any other, and its `because:` text is in the step's
summary: the forward direction is known, so that is not a gap. A value the
caller was refused is an `:unreadable` gap and no step, because a step would
name the source row. The `antecedents` are the source value addresses: the
walk that called `value/3` asks the source's own explainer about each one,
and a facade over a facade is two such hops. The address type tokens belong
to the host, which is why `source_type` is an argument.
