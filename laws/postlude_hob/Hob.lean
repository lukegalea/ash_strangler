-- SPDX-FileCopyrightText: 2026 Luke Galea
--
-- SPDX-License-Identifier: MIT

module
public import Lynx
public import Elixir.AshStrangler.UuidV8
public import Erlang.program
@[expose] public section

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Elixir.AshStrangler.UuidV8

/-- 128 bits are a byte-aligned bitstring. -/
theorem decode_bits_hob (N : Nat) :
    ∃ (bytes : ByteArray) (valid : Lynx.Term.Bitstring.Valid bytes 0), Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (N : Int) 128 false) = Lynx.Term.bitstring bytes 0 valid := by
  have hl : (Lynx.Term.Bitstring.integerBits (N : Int) 128 false).length % 8 = 0 := by simp
  refine ⟨Lynx.Term.Bitstring.pack (Lynx.Term.Bitstring.integerBits (N : Int) 128 false), by simp, ?_⟩
  unfold Lynx.Term.Bitstring.ofBits
  congr 1
  · exact Fin.ext hl

end Elixir.AshStrangler.UuidV8
