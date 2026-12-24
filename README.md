<!--
SPDX-FileCopyrightText: 2026 Luke Galea

SPDX-License-Identifier: MIT
-->

# AshStrangler

<!-- package-card:overview:start -->

Strangler-fig migrations for Ash: map an Ash resource onto a legacy Postgres schema and move it through the migration phases without hand-writing SQL.

- **Status:** early. Alpha, 0.x. v0.4.0 is tagged and main carries unreleased changes.
- **On the [spectrum](https://github.com/lukegalea/ash_enterprise/blob/main/docs/manifesto/08-models-observe-declarations-decide.md#the-spectrum):** a rule, a decision table or a constraint. The mapping is declared once and checked before it runs.
- **Where it fits:** [the domain map](https://github.com/lukegalea/ash_enterprise/blob/main/docs/DOMAIN-MAP.md).

<!-- package-card:overview:end -->

## The idea in thirty seconds

Describe the legacy table as a read-only Ash resource (the *twin*;
`mix ash_strangler.gen.twin` reads it out of the database). Then declare on your new resource how
each attribute comes out of it:

```elixir
strangler do
  phase :read_from_legacy

  source MyApp.Legacy.Accounts do
    # Legacy has integer ids and you want UUIDs. Derived deterministically,
    # so there is no lookup table and no join.
    key :id, from: :id, strategy: {:uuid_v5, namespace: "6b1e8b2c-6f6d-4a4a-9f1a-5b0e0d3c4a71"}

    # No cast. The twin says `email` is text and the attribute says it is
    # `:ci_string`, so `(email)::citext` is derived from those two facts.
    map :email, from: :email

    concat :full_name,
      from: [:first_name, :last_name],
      separator: " ",
      read_only?: true,
      because: "Not decomposable: 'de la Cruz' splits wrong, and no separator fixes it."

    # Four columns that could always contradict each other, collapsed into
    # one value — and back. Each clause carries a forward guard AND the
    # backward assignment, so the reverse is total by construction rather
    # than something you write a second time and hope matches.
    collapse :status do
      hit_policy :first

      state :archived,
        when: expr(is_deleted),
        set: [is_deleted: true, cancelled_at: nil, approved_at: nil]

      state :cancelled,
        when: expr(not is_nil(cancelled_at)),
        set: [is_deleted: false, cancelled_at: touch(), approved_at: nil]

      state :active,
        when: expr(not is_nil(approved_at)),
        set: [is_deleted: false, cancelled_at: nil, approved_at: touch()]

      # `:otherwise` is what makes the projection total over rows the old
      # application was never stopped from writing. Without it, the compiler
      # tells you which combination of guards has no clause.
      state :pending,
        when: :otherwise,
        set: [is_deleted: false, cancelled_at: nil, approved_at: nil]
    end
  end
end
```

The package generates a PostgreSQL view with the shape you designed, over the rows the old
application still writes, and `INSTEAD OF` triggers where a view cannot take a write by itself. Both
applications then work on the same rows, in one database and one transaction.

```bash
mix ash_strangler.check          # does the legacy data satisfy your new model?
mix ash_strangler.gen.migration  # generate the compatibility layer
mix ecto.migrate
```

## Why declare the mapping

A migration's mapping usually lives in several places: a migration, a trigger function, an
application model and a runbook. Nothing keeps them agreeing. Here it is one declaration, so the
compiler can refuse a mapping that does not hold up: an attribute with no legacy source, a value
table that is not total, two mappings writing one column
([every check](documentation/topics/what-it-refuses.md)).

You move across in phases, and you decide when:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> read_from_legacy
    read_from_legacy --> dual_write: turn writes on
    dual_write --> read_from_new: after the backfill
    read_from_new --> decommissioned: old app switched off
    decommissioned --> [*]
```

Every step but the last is reversible ([the phase model](documentation/topics/phases.md)).

## Installation

```elixir
def deps do
  [
    {:ash_strangler, github: "lukegalea/ash_strangler"}
  ]
end
```

Then add `:ash_strangler` to `import_deps` in `.formatter.exs`, or run `mix ash_strangler.install`
(it needs `igniter`), which does the same.

- Elixir 1.20 or later, and Ash 3.39 or later.
- PostgreSQL. CI runs PostgreSQL 16.
- `ash_postgres` is an optional dependency, but SQL generation needs it: add it to your own deps.
- Two PostgreSQL extensions, when the mapping uses them: `uuid-ossp` for a `:uuid_v5` key (the view calls
  `uuid_generate_v5`), and `citext` for a `:ci_string` attribute. The example above uses both. List them in
  your repo's `installed_extensions/0`.

## Works with

<!-- package-card:works-with:start -->

| With | You get | How it arrives | Where they join |
|---|---|---|---|
| `ash_postgres` | The views, triggers, indexes and migrations over the legacy tables. | optional dependency | [code](lib/ash_strangler/migration.ex) |
| `ash_state_machine` | A lifecycle collapsed from legacy flags, checked against the state machine. | development and tests | [code](lib/ash_strangler/verifiers/verify_state_machine_backed.ex) |
| `ash_archival` | Archive and cascade behaviour carried through to the legacy rows. | optional dependency | [code](lib/ash_strangler/verifiers/verify_archival.ex) |
| `ash_events` | Replay is refused while rows are shared, when the host calls the guard. | optional dependency | [code](lib/ash_strangler/ash_events.ex) |
| `ash_provenance` | "Where did this value come from?" answered for a facade's field. | optional dependency | [code](lib/ash_strangler/facade/explain.ex) |
| `ash_diagram` | Diagrams of the mapping, generated from the declaration. | optional dependency | [code](lib/ash_strangler/diagram/mapping.ex) |
| `ash_journeys` | A journey can wait until a change is visible on the other side. | joined by the host, or by the other package | [code](lib/ash_strangler/visibility.ex) |

<!-- package-card:works-with:end -->

## What it adds

<!-- package-card:surfaces:start -->

| Surface | Kind |
|---|---|
| [`strangler do … end`](lib/ash_strangler/resource.ex) | DSL on a resource: the mapping and its phase |
| [Twin, union, derived, facade, estate and key kinds](lib/ash_strangler/twin.ex) | further DSLs for legacy shapes |
| [`mix ash_strangler.gen.twin`](lib/mix/tasks/ash_strangler.gen.twin.ex) | mix task: read a legacy relation into a resource |
| [`mix ash_strangler.check`](lib/mix/tasks/ash_strangler.check.ex) | mix task: test the new model against the legacy data |
| [`mix ash_strangler.gen.migration`](lib/mix/tasks/ash_strangler.gen.migration.ex) | mix task: build the compatibility layer |
| [`mix ash_strangler.gen.diagram`](lib/mix/tasks/ash_strangler.gen.diagram.ex) | mix task: draw the mapping |
| [`AshStrangler.Listener`](lib/ash_strangler/listener.ex) | process: legacy writes become Ash notifications |

<!-- package-card:surfaces:end -->

## See it working

<!-- package-card:journeys:start -->

- [Work with the old system's people](https://github.com/lukegalea/ash_enterprise/blob/main/docs/journeys/en/work_with_the_old_systems_people.md)

A worked example that CI runs: [`test/ash_strangler/round_trip_test.exs`](test/ash_strangler/round_trip_test.exs).

<!-- package-card:journeys:end -->

The diagrams below are generated from the demo resources in
[`test/support/demo.ex`](test/support/demo.ex), and
[a test](test/ash_strangler/diagram_test.exs) fails when they go stale. The legacy schema diagram is
written by hand and checked against the demo's table definition.

The mapping of `Customer`, where four legacy columns become one lifecycle
([what each mark means](documentation/topics/tour.md#and-here-is-what-that-mapping-actually-does)):

```mermaid
flowchart LR
  subgraph legacy_demo_legacy_accounts ["demo_legacy.accounts"]
    direction TB
    l_demo_legacy_accounts__id["id : Integer"]
    l_demo_legacy_accounts__email["email : String"]
    l_demo_legacy_accounts__first_name["first_name : String"]
    l_demo_legacy_accounts__last_name["last_name : String"]
    l_demo_legacy_accounts__is_deleted["is_deleted : Boolean"]
    l_demo_legacy_accounts__cancelled_at["cancelled_at : NaiveDatetime"]
    l_demo_legacy_accounts__approved_at["approved_at : NaiveDatetime"]
    l_demo_legacy_accounts__id ~~~ l_demo_legacy_accounts__email
    l_demo_legacy_accounts__email ~~~ l_demo_legacy_accounts__first_name
    l_demo_legacy_accounts__first_name ~~~ l_demo_legacy_accounts__last_name
    l_demo_legacy_accounts__last_name ~~~ l_demo_legacy_accounts__is_deleted
    l_demo_legacy_accounts__is_deleted ~~~ l_demo_legacy_accounts__cancelled_at
    l_demo_legacy_accounts__cancelled_at ~~~ l_demo_legacy_accounts__approved_at
  end
  t_customer__id{{"uuid_v5(ns, 'demo_legacy.accounts:' || id)"}}
  t_customer__full_name{{"concat"}}
  t_customer__status{{"collapse"}}
  t_customer__organization_id{{"opaque"}}
  t_customer__id ~~~ t_customer__full_name
  t_customer__full_name ~~~ t_customer__status
  t_customer__status ~~~ t_customer__organization_id
  subgraph resource_customer ["Customer - demo.customers (view) - writes: triggers"]
    direction TB
    n_customer__id(["id : UUID PK"])
    n_customer__email(["email : CiString"])
    n_customer__full_name(["full_name : String"])
    n_customer__status(["status : Atom [pending, active, cancelled, archived]"])
    n_customer__organization_id(["organization_id : UUID"])
    n_customer__id ~~~ n_customer__email
    n_customer__email ~~~ n_customer__full_name
    n_customer__full_name ~~~ n_customer__status
    n_customer__status ~~~ n_customer__organization_id
  end
  l_demo_legacy_accounts__id --> t_customer__id
  t_customer__id ==>|"key"| n_customer__id
  l_demo_legacy_accounts__email <-->|"cast"| n_customer__email
  l_demo_legacy_accounts__first_name --> t_customer__full_name
  l_demo_legacy_accounts__last_name --> t_customer__full_name
  t_customer__full_name -.->|"read only - Not decomposable: 'de la Cruz' splits wrong,..."| n_customer__full_name
  l_demo_legacy_accounts__is_deleted --> t_customer__status
  l_demo_legacy_accounts__cancelled_at --> t_customer__status
  l_demo_legacy_accounts__approved_at --> t_customer__status
  t_customer__status --o|"collapse - reverses modulo a declared value"| n_customer__status
  l_demo_legacy_accounts__id --> t_customer__organization_id
  t_customer__organization_id -.-|"opaque - Derived from the same legacy row; the split is..."| n_customer__organization_id
```

<details>
<summary><b>Before and after, the overview and the lifecycle</b></summary>

Before, one legacy table:

```mermaid
erDiagram
  accounts {
    bigserial id PK
    text email
    text first_name
    text last_name
    text company_name
    text company_vat
    text addr_line1
    text addr_city
    boolean is_active
    boolean is_deleted
    timestamp approved_at
    timestamp cancelled_at
  }
```

After, the model as `ash_diagram` renders it from the resources. The legacy table appears because
`AshStrangler.Resource` implements `ash_diagram`'s extension hook:

```mermaid
erDiagram
  "AshStrangler.Demo.Address"["Address"] {
    String？ line1
    String？ city
  }
  "AshStrangler.Demo.Customer"["Customer"] {
    CiString email
    String？ full_name
    Atom status
    UUID？ organization_id
  }
  "AshStrangler.Demo.Organization"["Organization"] {
    String？ name
    String？ vat_number
  }
  "AshStrangler.Demo.Customer" |o--o{ "AshStrangler.Demo.Organization" : ""
  "AshStrangler.Demo.Address" |o--|| "AshStrangler.Demo.Customer" : ""
  "demo_legacy.accounts"["demo_legacy.accounts"] {
    column addr_city
    column addr_line1
    column approved_at
    column cancelled_at
    column company_name
    column company_vat
    column email
    column first_name
    column id
    column is_deleted
    column last_name
  }
  "demo_legacy.accounts" ||..o{ "AshStrangler.Demo.Address" : "strangler"
  "demo_legacy.accounts" ||..o{ "AshStrangler.Demo.Customer" : "strangler"
  "demo_legacy.accounts" ||..o{ "AshStrangler.Demo.Organization" : "strangler"
```

One table, three views, which way writes flow, and the phase
(`mix ash_strangler.gen.diagram --type overview`):

```mermaid
flowchart LR
  subgraph legacy ["Legacy schema"]
    direction TB
    rel_demo_legacy_accounts[("demo_legacy.accounts")]
  end
  subgraph strangled ["The strangled model - phase: read_from_legacy"]
    direction TB
    res_customer["Customer - demo.customers (view) - writes: triggers"]
    res_organization["Organization - demo.organizations (view) - writes: auto"]
    res_address["Address - demo.addresses (view) - writes: auto"]
    res_customer ~~~ res_organization
    res_organization ~~~ res_address
  end
  rel_demo_legacy_accounts <-->|"4 mapped, 2 read only"| res_customer
  rel_demo_legacy_accounts <-->|"2 mapped"| res_organization
  rel_demo_legacy_accounts <-->|"2 mapped"| res_address
```

The lifecycle, as `ash_state_machine` renders it:

```mermaid
stateDiagram-v2
pending --> active: approve
active --> cancelled: cancel
cancelled --> archived: archive
active --> archived: archive
pending --> cancelled: cancel
pending --> archived: archive
```

</details>

## Formal verification

A growing part of this package's behaviour is pinned by machine-checked proofs. Each file in
`laws/` declares *laws* — precise statements of what a function must do — and a Lean proof
checks them against the real implementation, which Lynx translates mechanically from the
Elixir source. A law that passes holds for every input in its stated domain, not just the
cases a hand-written test thought of.

Run them with:

```sh
LYNX_CACHE=0 MIX_ENV=laws mix test laws --only laws
```

What is covered today, and what each result means for you:

- **Decode round trips** (`lens_round_trip`, `lens_decode_general`, `decode_bits`,
  `nil_parts`, `round_trip_*`). Every facade value written through a decode lens reads back
  as the same modern value, at every supported width, with or without nil parts, and the
  legacy encoding never loses information on the proved domains.
- **Inversion and obligations** (`inversion_arms`, `inversion_decode`,
  `decode_obligations*`). The backward plan a `where` clause takes is total: it either
  produces an exact predicate over the legacy columns or refuses, and the obligations a
  lens declares are the ones the executor checks.
- **Translate's filter walk** (`translate_backward` and the filter-walk laws its moduledoc
  points to). A filter the translator cannot fully translate is *refused, never silently
  dropped*: every refused node is reported, and a translated filter holds no facade
  reference the source cannot run.
- **Scalar evaluation** (`eval_chain`, `eval_null`, `estate_writers`). The evaluator's
  chain semantics and null handling match the declared scalar contracts.

Each law file's moduledoc lists what is *not* proved, so the edges of every guarantee are
written down next to the code that carries them. Proof scripts live beside the sources
they verify; nothing here adds a runtime dependency — the laws run in CI, not in your app.

## What it does not do

<!-- package-card:limits:start -->

- One database and one transaction. A new schema in a different database needs change data capture instead.
- Notifications are at-most-once and held in memory. Use the change ledger when a legacy write must be ingested.
- With the ledger on, the legacy application's write includes an insert into your table.
- The last phase, decommissioned, is one-way.
- A mapping that needs triggers cannot take upserts, so AshAuthentication's `oauth2` and `oidc` strategies cannot be used on it.
- Columns reached through a relationship are read-only, and a `has_many` in a mapping is refused.

<!-- package-card:limits:end -->

## Guides

- [A tour](documentation/topics/tour.md): the problem, a worked re-model and the generated SQL.
- [How it works](documentation/topics/how-it-works.md): the mechanism from first principles.
- [Integrating with an existing host](documentation/topics/integrating-with-a-host.md): a walkthrough.
- [The phase model](documentation/topics/phases.md): what each phase generates, and how to move.
- [What it refuses to generate](documentation/topics/what-it-refuses.md): every check.
- [The transform layer](documentation/topics/the-transform-layer.md): the typed grammar and proof obligations.
- [Keys and references](documentation/topics/keys-and-references.md): UUIDs over integer keys.
- [Out-of-resource mappings](documentation/topics/out-of-resource-mappings.md): Spark fragments.
- [Shared rows](documentation/topics/shared-rows.md): one database, two schemas, one transaction.
- [Extension stores](documentation/topics/extension-stores.md): host-owned columns beside legacy rows.
- [State machines over collapse](documentation/topics/state-machines-over-collapse.md): one lifecycle.
- [Union sources](documentation/topics/unions.md): several legacy tables as one relation.
- [Derived rows](documentation/topics/derived-rows.md): several things held in one legacy row.
- [Facades](documentation/topics/facades.md): another vocabulary over one resource's rows.
- [Estates](documentation/topics/estates.md): find legacy columns no mapping reads.
- [Snapshots](documentation/topics/snapshots.md): pinning the legacy schema.
- [Codegen](documentation/topics/codegen.md): catching a stale compatibility layer without a database.
- [Backfill and reconciliation](documentation/topics/backfill-and-reconciliation.md)
- [Notifications](documentation/topics/notifications.md): legacy writes as Ash notifications.
- [The change ledger](documentation/topics/the-change-ledger.md): durable capture of legacy writes.
- [Observations](documentation/topics/observations.md): row changes as facts, with receipts and replay.
- [Platform conventions](documentation/topics/platform-conventions.md): provenance, archival, AshEvents.
- DSL reference: [Resource](documentation/dsls/DSL-AshStrangler.Resource.md),
  [Twin](documentation/dsls/DSL-AshStrangler.Twin.md),
  [Union](documentation/dsls/DSL-AshStrangler.Union.md),
  [Derived](documentation/dsls/DSL-AshStrangler.Derived.md),
  [Estate](documentation/dsls/DSL-AshStrangler.Estate.md),
  [Facade](documentation/dsls/DSL-AshStrangler.Facade.md),
  [KeyKinds](documentation/dsls/DSL-AshStrangler.KeyKinds.md).
- [`usage-rules.md`](usage-rules.md): rules for coding agents editing a mapping.

## Contributing

Issues and pull requests are welcome. The suite runs against a real PostgreSQL: `mix test` with a
server on `localhost:5432`, or set `DB_HOST` and `PGPORT`.

Run `bin/install-hooks` once per clone. Git then runs `.githooks/pre-push` before every push: it
runs `scripts/pre-ci --only push`, the static checks CI runs (compile with warnings as errors,
format, Credo, the Spark formatter and cheat sheets, unused dependencies and the Iron Laws judge).
CI runs its static steps from the same script, so the hook and CI check the same list.

Agents working in the repository: read [AGENTS.md](AGENTS.md) before changing it.

## Licence

[MIT](LICENSE).
