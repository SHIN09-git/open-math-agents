import FiveAP117
import Std.Tactic.BVDecide

/-! Local exclusion for the MacChan1203 68-set in [1,116]. The overlap theorem is
about every subset of [1,117] satisfying its hypotheses. The SAT certificates use
Lean's native LRAT checker, as implemented by the standard bv_decide tactic. -/
namespace FiveAP117

set_option maxRecDepth 200000
set_option maxHeartbeats 30000000

private theorem no_trade (v : BitVec 117) (h : FreeBits v)
    (pins_kept : v &&& pinsMask = pinsMask) (k : ℕ) (hk : k ≤ 10)
    (drop : (oldMask &&& ~~~v).cpop.toNat ≤ k)
    (add : k+1 ≤ (v &&& ~~~oldMask).cpop.toNat) : False := by
  have small : k+1 < 2^117 := lt_of_le_of_lt (by omega : k+1 ≤ 11) (by decide)
  have low : (oldMask &&& ~~~v).cpop ≤ BitVec.ofNat 117 k := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^117)] using drop
  have high : BitVec.ofNat 117 (k+1) ≤ (v &&& ~~~oldMask).cpop := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using add
  clear drop add small
  have d1 : v &&& (v >>> 1) &&& (v >>> 2) &&& (v >>> 3) &&& (v >>> 4) = 0 := h ⟨0, by decide⟩
  have d2 : v &&& (v >>> 2) &&& (v >>> 4) &&& (v >>> 6) &&& (v >>> 8) = 0 := h ⟨1, by decide⟩
  have d3 : v &&& (v >>> 3) &&& (v >>> 6) &&& (v >>> 9) &&& (v >>> 12) = 0 := h ⟨2, by decide⟩
  have d4 : v &&& (v >>> 4) &&& (v >>> 8) &&& (v >>> 12) &&& (v >>> 16) = 0 := h ⟨3, by decide⟩
  have d5 : v &&& (v >>> 5) &&& (v >>> 10) &&& (v >>> 15) &&& (v >>> 20) = 0 := h ⟨4, by decide⟩
  have d6 : v &&& (v >>> 6) &&& (v >>> 12) &&& (v >>> 18) &&& (v >>> 24) = 0 := h ⟨5, by decide⟩
  have d7 : v &&& (v >>> 7) &&& (v >>> 14) &&& (v >>> 21) &&& (v >>> 28) = 0 := h ⟨6, by decide⟩
  have d8 : v &&& (v >>> 8) &&& (v >>> 16) &&& (v >>> 24) &&& (v >>> 32) = 0 := h ⟨7, by decide⟩
  have d9 : v &&& (v >>> 9) &&& (v >>> 18) &&& (v >>> 27) &&& (v >>> 36) = 0 := h ⟨8, by decide⟩
  have d10 : v &&& (v >>> 10) &&& (v >>> 20) &&& (v >>> 30) &&& (v >>> 40) = 0 := h ⟨9, by decide⟩
  have d11 : v &&& (v >>> 11) &&& (v >>> 22) &&& (v >>> 33) &&& (v >>> 44) = 0 := h ⟨10, by decide⟩
  have d12 : v &&& (v >>> 12) &&& (v >>> 24) &&& (v >>> 36) &&& (v >>> 48) = 0 := h ⟨11, by decide⟩
  have d13 : v &&& (v >>> 13) &&& (v >>> 26) &&& (v >>> 39) &&& (v >>> 52) = 0 := h ⟨12, by decide⟩
  have d14 : v &&& (v >>> 14) &&& (v >>> 28) &&& (v >>> 42) &&& (v >>> 56) = 0 := h ⟨13, by decide⟩
  have d15 : v &&& (v >>> 15) &&& (v >>> 30) &&& (v >>> 45) &&& (v >>> 60) = 0 := h ⟨14, by decide⟩
  have d16 : v &&& (v >>> 16) &&& (v >>> 32) &&& (v >>> 48) &&& (v >>> 64) = 0 := h ⟨15, by decide⟩
  have d17 : v &&& (v >>> 17) &&& (v >>> 34) &&& (v >>> 51) &&& (v >>> 68) = 0 := h ⟨16, by decide⟩
  have d18 : v &&& (v >>> 18) &&& (v >>> 36) &&& (v >>> 54) &&& (v >>> 72) = 0 := h ⟨17, by decide⟩
  have d19 : v &&& (v >>> 19) &&& (v >>> 38) &&& (v >>> 57) &&& (v >>> 76) = 0 := h ⟨18, by decide⟩
  have d20 : v &&& (v >>> 20) &&& (v >>> 40) &&& (v >>> 60) &&& (v >>> 80) = 0 := h ⟨19, by decide⟩
  have d21 : v &&& (v >>> 21) &&& (v >>> 42) &&& (v >>> 63) &&& (v >>> 84) = 0 := h ⟨20, by decide⟩
  have d22 : v &&& (v >>> 22) &&& (v >>> 44) &&& (v >>> 66) &&& (v >>> 88) = 0 := h ⟨21, by decide⟩
  have d23 : v &&& (v >>> 23) &&& (v >>> 46) &&& (v >>> 69) &&& (v >>> 92) = 0 := h ⟨22, by decide⟩
  have d24 : v &&& (v >>> 24) &&& (v >>> 48) &&& (v >>> 72) &&& (v >>> 96) = 0 := h ⟨23, by decide⟩
  have d25 : v &&& (v >>> 25) &&& (v >>> 50) &&& (v >>> 75) &&& (v >>> 100) = 0 := h ⟨24, by decide⟩
  have d26 : v &&& (v >>> 26) &&& (v >>> 52) &&& (v >>> 78) &&& (v >>> 104) = 0 := h ⟨25, by decide⟩
  have d27 : v &&& (v >>> 27) &&& (v >>> 54) &&& (v >>> 81) &&& (v >>> 108) = 0 := h ⟨26, by decide⟩
  have d28 : v &&& (v >>> 28) &&& (v >>> 56) &&& (v >>> 84) &&& (v >>> 112) = 0 := h ⟨27, by decide⟩
  have d29 : v &&& (v >>> 29) &&& (v >>> 58) &&& (v >>> 87) &&& (v >>> 116) = 0 := h ⟨28, by decide⟩
  clear h
  unfold oldMask at low high
  unfold pinsMask at pins_kept
  interval_cases k <;> bv_decide (config := {timeout := 450})

/-- An admissible 69-set containing the four endpoints drops at least 11 of the
published 68 entries. The numerical upper bound at length 115 is not used here. -/
theorem retained_at_most_57 {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 117)
    (size : s.card = 69) (ends : pins ⊆ s) (valid : NoFive s) :
    (s ∩ oldSet).card ≤ 57 := by
  have e := encode_subset ends 117
  rw [encode_pins] at e
  have dsub : s \ oldSet ⊆ Finset.Icc 1 117 :=
    fun _ hx => inside (Finset.mem_sdiff.mp hx).1
  have osub : oldSet \ s ⊆ Finset.Icc 1 117 :=
    fun _ hx => old_subset (Finset.mem_sdiff.mp hx).1
  have drops := count_encode osub
  have adds := count_encode dsub
  rw [encode_diff, encode_old] at drops adds
  have ds := Finset.card_sdiff_add_card_inter oldSet s
  have ns := Finset.card_sdiff_add_card_inter s oldSet
  rw [old_card, Finset.inter_comm oldSet s] at ds
  rw [size] at ns
  by_contra! too_many
  exact no_trade (encode s 117) ((free_iff inside).mpr valid) e
    (oldSet \ s).card (by omega) (by omega) (by omega)

#print axioms retained_at_most_57
end FiveAP117
