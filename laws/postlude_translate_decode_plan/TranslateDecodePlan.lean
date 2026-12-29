-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module

public import Lynx
public import Elixir.AshStrangler.Laws.TranslateDecodePlanTest
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Elixir.AshStrangler.TranslateDecodePlan

end Elixir.AshStrangler.TranslateDecodePlan
