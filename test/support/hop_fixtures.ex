# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

defmodule AshStrangler.Test.Hops.Domain do
  @moduledoc "Domain for the hop fixtures. Test-env only."
  use Ash.Domain, validate_config_inclusion?: false

  resources do
    resource AshStrangler.Test.Hops.Owned
    resource AshStrangler.Test.Hops.OwnedDefaultSchema
    resource AshStrangler.Test.Hops.NoTable
    resource AshStrangler.Test.Hops.EmptySchema
    resource AshStrangler.Test.Hops.NoRepo
    resource AshStrangler.Test.Hops.Plain
  end
end

defmodule AshStrangler.Test.Hops.RaisingRepo do
  @moduledoc """
  A repo whose `config/0` raises. A hop's `relation` is read from declarations,
  so no test that reads one may ever reach this function.
  """

  def config, do: raise("a hop relation must not read the repo's configuration")
end

defmodule AshStrangler.Test.Hops.Owned do
  @moduledoc "An owned Postgres resource on a repo that cannot be configured."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: AshPostgres.DataLayer

  postgres do
    table "hop_things"
    schema "hops"
    repo AshStrangler.Test.Hops.RaisingRepo
    migrate? false
  end

  attributes do
    uuid_primary_key :id
  end
end

defmodule AshStrangler.Test.Hops.OwnedDefaultSchema do
  @moduledoc "An owned Postgres resource that declares no schema."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: AshPostgres.DataLayer

  postgres do
    table "hop_defaults"
    repo AshStrangler.Test.Hops.RaisingRepo
    migrate? false
  end

  attributes do
    uuid_primary_key :id
  end
end

defmodule AshStrangler.Test.Hops.NoTable do
  @moduledoc "A Postgres resource with no table: polymorphic, so it compiles."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: AshPostgres.DataLayer

  postgres do
    polymorphic? true
    repo AshStrangler.Test.Hops.RaisingRepo
    migrate? false
  end

  attributes do
    uuid_primary_key :id
  end
end

defmodule AshStrangler.Test.Hops.EmptySchema do
  @moduledoc "A Postgres resource whose declared schema is empty."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: AshPostgres.DataLayer

  postgres do
    table "hop_empty"
    schema ""
    repo AshStrangler.Test.Hops.RaisingRepo
    migrate? false
  end

  attributes do
    uuid_primary_key :id
  end
end

defmodule AshStrangler.Test.Hops.NoRepo do
  @moduledoc "A Postgres resource whose repo function names no repo."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: AshPostgres.DataLayer

  postgres do
    table "hop_norepo"
    repo fn _resource, _type -> nil end
    migrate? false
  end

  attributes do
    uuid_primary_key :id
  end
end

defmodule AshStrangler.Test.Hops.Plain do
  @moduledoc "A resource with no strangler declaration and no Postgres data layer."
  use Ash.Resource,
    domain: AshStrangler.Test.Hops.Domain,
    data_layer: Ash.DataLayer.Simple

  attributes do
    uuid_primary_key :id
  end
end
