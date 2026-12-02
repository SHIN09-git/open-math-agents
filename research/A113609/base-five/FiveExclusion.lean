import FiveRepresentation
import ThirdPrime
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # The odd-exponent gap with base 5 and the Pell third-prime criterion -/
namespace A113609.BaseFive

open A113609.ThirdPrime

/-- The prime below an odd power 5X²+2 must itself be 2 modulo 5. -/
theorem prime_residue_five {r : ℕ} (hr : r.Prime) (hr5 : 5<r) (j : ℕ) (X : ℤ)
    (h : 5*X^2+2=(r:ℤ)^(2*j+1)) : r%5=2 := by
  obtain ⟨s,hs⟩ := prime_descent hr hr5 j X h
  omega

/-- The descent already closes the class 583 modulo 600, for any X. -/
theorem no_representation_583 {r : ℕ} (hr : r.Prime) (hc : r%600=583)
    (j : ℕ) (X : ℤ) : 5*X^2+2 ≠ (r:ℤ)^(2*j+1) := by
  intro h
  have hm := prime_residue_five hr (by omega) j X h
  omega

/-- Neither prime power can be the larger one, for odd exponents at least 3. -/
theorem no_odd_gap {r : ℕ} (hr : r.Prime) (hr5 : 5<r) (i j : ℕ) :
    5^(2*i+3)+2 ≠ r^(2*j+3) ∧ r^(2*j+3)+2 ≠ 5^(2*i+3) := by
  constructor
  · intro hg
    have hz : (5:ℤ)^(2*i+3)+2=(r:ℤ)^(2*j+3) := by exact_mod_cast hg
    have hN : 5*((5:ℤ)^(i+1))^2+2=(r:ℤ)^(2*(j+1)+1) := by
      rw [show 2*(j+1)+1=2*j+3 by omega, ← hz, ← pow_mul,
        show 2*i+3=(i+1)*2+1 by omega, pow_succ']
    obtain ⟨s,hs⟩ := prime_descent hr hr5 (j+1) _ hN
    have hrz : (5:ℤ)<r := by exact_mod_cast hr5
    have hs0 : s≠0 := by
      intro h
      rw [h] at hs
      norm_num at hs
      omega
    have hy := abs_pos.mpr hs0
    have hn : ((r:ℤ)-1)^2-5*r*|s|^2=1 := by rw [sq_abs,hs]; ring
    have hd := A113609.product_dvd_pell_y (by decide : Nat.Prime 5) hr (by decide)
      (by omega) hr5.ne hg (by omega : 0<(r:ℤ)-1) hy hn
    have hshort : |s|<(r:ℤ) := by
      nlinarith only [hs, sq_abs s, hy,
        mul_nonneg hy.le (show 0≤|s|-1 by omega)]
    exact hshort.not_ge (Int.le_of_dvd hy ((dvd_mul_left (r:ℤ) 5).trans hd))
  · intro hg
    have hm := congrArg (fun k : ℕ => (k : ZMod 3)) hg
    push_cast at hm
    rw [pow_add (5:ZMod 3), pow_mul, show (5:ZMod 3)^2=1 by decide, one_pow, one_mul,
      show (5:ZMod 3)^3=2 by decide] at hm
    have hnz : (r:ZMod 3)≠0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1
        ((ZMod.natCast_eq_zero_iff r 3).1 h)
      omega
    have hzero : (r:ZMod 3)^(2*j+3)+2=0+2 := by simpa only [zero_add] using hm
    exact pow_ne_zero _ hnz (add_right_cancel hzero)

/-- The only smaller odd prime distinct from 5 is 3. The previously proved
twin-prime obstruction covers it in both directions. -/
theorem no_odd_gap_distinct {r : ℕ} (hr : r.Prime) (hr2 : 2<r) (hne : 5≠r) (i j : ℕ) :
    5^(2*i+3)+2 ≠ r^(2*j+3) ∧ r^(2*j+3)+2 ≠ 5^(2*i+3) := by
  by_cases hr5 : 5<r
  · exact no_odd_gap hr hr5 i j
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
  have hr3 : r=3 := by omega
  rw [hr3]
  exact ⟨A113609.twin_prime_bases (by decide) Nat.prime_three (by decide) (by decide)
      (Or.inr rfl), A113609.twin_prime_bases Nat.prime_three (by decide) (by decide)
      (by decide) (Or.inl rfl)⟩

/-- Every Pell solution with an odd denominator divisible by 5r has a third
prime in that denominator, including the fundamental solution when it qualifies. -/
theorem third_for_base_five {r x y : ℕ} (hr : r.Prime) (hr2 : 2<r) (hne : 5≠r) (hy : Odd y)
    (hd : 5*r∣y) (hn : x^2=1+5*r*y^2) : HasThird 5 r y := by
  by_contra hthird
  have hypos : 0<y := by obtain ⟨k,h⟩ := hy; omega
  have hpos : 0<y^2 := by positivity
  have hlarge : 2<x := by
    by_contra! hx
    have hsq := Nat.pow_le_pow_left hx 2
    have hD := Nat.mul_le_mul (Nat.mul_le_mul (show 2<5 by decide) hr2) (show 1≤y^2 from hpos)
    omega
  have ho := ((show Odd (5:ℕ) by decide).mul (hr.odd_of_ne_two (by omega))).mul (hy.pow (n:=2))
  have he : Even (x^2) := hn ▸ (show Odd (1:ℕ) by decide).add_odd ho
  obtain ⟨i,j,hg⟩ := gap_of_no_third (by decide) hr hne hlarge (Nat.even_pow.1 he).1
    hypos hn hd hthird
  exact hg.elim (no_odd_gap_distinct hr hr2 hne i j).1 (no_odd_gap_distinct hr hr2 hne i j).2

/-- Each of the eight previously surviving progressions contains arbitrarily
large primes, all subject to the unconditional base-five exclusion. -/
theorem unbounded_in_eight {a : ℕ} (ha : a ∈ fiveResidues) (B : ℕ) :
    ∃ r>B, r.Prime ∧ r%600=a ∧
      ∀ x y : ℕ, Odd y → 5*r∣y → x^2=1+5*r*y^2 → HasThird 5 r y := by
  have admissible : ∀ a ∈ fiveResidues, a.Coprime 600 ∧ a<600 := by decide
  obtain ⟨hcop,hlt⟩ := admissible a ha
  obtain ⟨r,hB,hr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 5) (by decide) hcop
  refine ⟨r,by omega,hr,?_,fun _ _ => third_for_base_five hr (by omega) (by omega)⟩
  exact Eq.trans (show r%600=a%600 from he) (Nat.mod_eq_of_lt hlt)

end A113609.BaseFive
