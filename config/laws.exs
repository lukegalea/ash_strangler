# SPDX-FileCopyrightText: 2026 Luke Galea
#
# SPDX-License-Identifier: MIT

# The laws run through `mix test` (with a path, so only the laws files load), and
# `test/test_helper.exs` provisions the database before ExUnit starts. They need the
# same repo configuration the tests use; nothing else in the laws env does.
import_config "test.exs"
