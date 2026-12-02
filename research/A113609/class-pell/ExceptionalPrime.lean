import PrimeCover
import Mathlib.NumberTheory.LucasPrimality

/-! # The large prime in Reinhart's list whose Pell denominator is divisible by it -/
namespace A113609.ClassPell

abbrev exceptional : ℕ := 39028039587479

/-- The Lucas certificate already used for this number in PellCandidates.lean. -/
theorem exceptional_prime : Nat.Prime 39028039587479 := by
  have fast (k : ℕ) : (13 : ZMod 39028039587479)^k = npowBinRec k 13 := by
    change npowRecAuto k (13 : ZMod 39028039587479) = _
    rw [npowRec_eq_npowBinRec]
  apply lucas_primality _ (13 : ZMod 39028039587479)
  · rw [fast]; decide
  · intro q hq hd
    change q ∣ 2*421*3187*3617*4021 at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 421),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3187),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3617),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4021)] at hd
    rcases hd with (((rfl | rfl) | rfl) | rfl) | rfl <;> rw [fast] <;> decide

private def residue (q k j : ℕ) : ℕ :=
  (((exceptional % q)^j % q + 2)^k) % q

/-- If ell divides b, Fermat's theorem permits residues zero and one. -/
private theorem fermat_test {q : ℕ} (hq : q.Prime) (z : ℕ) :
    z^(q-1) ≡ 0 [MOD q] ∨ z^(q-1) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hz : (z : ZMod q) = 0
  · left
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    rw [hz, zero_pow (by have := hq.two_le; omega : q-1≠0)]
  · right
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    exact ZMod.pow_card_sub_one_eq_one hz

private theorem reject_exponent {r a b ell q d k : ℕ} (hq : q.Prime) (hdk : ell*k=q-1)
    (hd : 0<d) (hd2 : 2∣d) (hper : exceptional^d ≡ 1 [MOD q])
    (check : ∀ j : Fin d, j.val%2=1 → (ell∣d → ¬ell∣j.val) →
      residue q k j.val ≠ 0 ∧ residue q k j.val ≠ 1)
    (ha : Odd a) (hna : ¬ell∣a) (hb : ell∣b) : exceptional^a+2 ≠ r^b := by
  intro gap
  let j : Fin d := ⟨a%d, Nat.mod_lt _ hd⟩
  have hjodd : j.val%2=1 := by
    change (a%d)%2=1
    rw [Nat.mod_mod_of_dvd _ hd2]
    obtain ⟨i,hi⟩ := ha
    omega
  have hja (he : ell∣d) : ¬ell∣j.val := by
    intro hj
    exact hna (Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq a d).of_dvd he).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hj)))
  obtain ⟨nozero,noone⟩ := check j hjodd hja
  have he : (exceptional % q)^j.val % q ≡ exceptional^a [MOD q] :=
    ((Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).pow j.val)).trans (reduce_exponent hper a).symm
  have hpow := (he.add_right 2).pow k
  rw [gap] at hpow
  obtain ⟨s,hs⟩ := hb
  have hrewrite : (r^b)^k = (r^s)^(q-1) := by
    rw [hs, ← hdk, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hrewrite] at hpow
  rcases fermat_test hq (r^s) with hz | ho
  · exact nozero (by simpa [residue, Nat.ModEq] using hpow.trans hz)
  · exact noone (by simpa [residue, Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hpow.trans ho)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
/-- The exact reduced-form enumeration supplies the displayed class-number
input. Every prime factor of b is then ruled out by one of five moduli. -/
theorem excluded_exceptional {r a b : ℕ} (hr : r.Prime) (ha : 2≤a) (hb : 2≤b)
    (classBound : 2*b ∣ 3284876) : exceptional^a+2 ≠ r^b := by
  intro gap
  have oa := large_gap_odd_lower exceptional_prime hr (by decide) ha hb gap
  obtain ⟨ell,hl,hd⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have hna : ¬ell∣a := by
    intro h
    have hz := Nat.dvd_gcd h hd
    rw [(GeneralGap.exponents_coprime (by decide : 0<exceptional) (by omega) gap).gcd_eq_one] at hz
    exact hl.not_dvd_one hz
  have hd' := hd.trans ((dvd_mul_left b 2).trans classBound)
  change ell ∣ 2*2*7*17*67*103 at hd'
  simp only [hl.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 67),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 103), or_self] at hd'
  rcases hd' with (((rfl|rfl)|rfl)|rfl)|rfl
  · apply reject_exponent (q:=3187) (d:=2) (k:=1593) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) _ oa hna hd gap
    decide +kernel
  · apply reject_exponent (q:=421) (d:=2) (k:=60) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) _ oa hna hd gap
    decide +kernel
  · apply reject_exponent (q:=137) (d:=34) (k:=8) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) _ oa hna hd gap
    decide +kernel
  · apply reject_exponent (q:=4021) (d:=2) (k:=60) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) _ oa hna hd gap
    decide +kernel
  · apply reject_exponent (q:=122777) (d:=1192) (k:=1192) (by norm_num) (by decide)
      (by decide) (by decide) (by decide +kernel) _ oa hna hd gap
    decide +kernel

end A113609.ClassPell
