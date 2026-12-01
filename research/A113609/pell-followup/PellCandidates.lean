import OddPowerGap
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Int.Basic

/-! # A113609: checking Pell candidates above the earlier base-product cutoff -/

namespace A113609.Followup

open Pell

/-- Every positive solution has denominator divisible by the fundamental
denominator. A single exact point can therefore exclude a given radicand. -/
theorem fundamental_y_dvd {D : ℤ} {f : Solution₁ D} (hf : IsFundamental f)
    (s : Solution₁ D) (hx : 0 < s.x) (hy : 0 ≤ s.y) : f.y ∣ s.y := by
  obtain ⟨n, rfl⟩ := hf.eq_pow_of_nonneg hx hy
  clear hx hy
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- For an even x, the two positive neighbors are prime powers exactly when
every prime factor of the Pell denominator y is one of the two bases. -/
theorem neighbors_iff_y_support {p r x y : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hx : 2 < x) (he : Even x) (hy : 0 < y)
    (hnorm : x^2 = 1+p*r*y^2) :
    (IsPrimePow (x-1) ∧ IsPrimePow (x+1)) ↔ y.primeFactors ⊆ {p,r} := by
  let a := x-1
  let b := x+1
  have ha : 1 < a := by dsimp [a]; omega
  have hb : 1 < b := by dsimp [b]; omega
  have hab : a.Coprime b := by
    have hao : Odd a := by
      obtain ⟨k,hk⟩ := he
      exact ⟨k-1, by dsimp [a]; omega⟩
    rw [show b = 2+a by dsimp [a,b]; omega, Nat.coprime_add_self_right]
    exact hao.coprime_two_right
  have eqn : a*b=p*r*y^2 := by
    have hax : a+1=x := by dsimp [a]; omega
    dsimp [b]
    nlinarith [hnorm, congrArg (·^2) hax]
  have hunion : a.primeFactors ∪ b.primeFactors = {p,r} ∪ y.primeFactors := by
    rw [← hab.primeFactors_mul, eqn, Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hr.ne_zero)
      (pow_ne_zero _ hy.ne'), Nat.primeFactors_mul hp.ne_zero hr.ne_zero,
      hp.primeFactors, hr.primeFactors, Nat.primeFactors_pow y (by decide : 2 ≠ 0)]
    simp
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hab.disjoint_primeFactors] at hcard
  have htwo : ({p,r} : Finset ℕ).card = 2 := by simp [hpr]
  have hapos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ha)
  have hbpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hb)
  change (IsPrimePow a ∧ IsPrimePow b) ↔ _
  simp only [isPrimePow_iff_card_primeFactors_eq_one]
  constructor
  · rintro ⟨ha1,hb1⟩
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left
      (s₁ := ({p,r} : Finset ℕ)) (s₂ := y.primeFactors)) (by omega)
    exact heq.symm ▸ Finset.subset_union_right (s₁ := ({p,r} : Finset ℕ)) (s₂ := y.primeFactors)
  · intro h
    rw [Finset.union_eq_left.mpr h, htwo] at hcard
    omega

/-- If x is even, a denominator of the shape D*k^3 cannot solve the positive
Pell equation: otherwise the coprime neighbors of x would be cubes two apart. -/
theorem no_cube_quotient {D x y : ℤ} (hx : 2 < x) (he : Even x)
    (hn : x^2-D*y^2=1) (k : ℤ) : y ≠ D*k^3 := by
  intro hy
  have ha : Odd (x-1) := by obtain ⟨v,hv⟩ := he; exact ⟨v-1, by omega⟩
  have hc : IsCoprime (x-1) (x+1) := by
    rw [show x+1 = 2+(x-1)*1 by ring]
    exact (Int.isCoprime_two_right.mpr ha).add_mul_left_right 1
  have hcube : (x-1)*(x+1)=(D*k^2)^3 := by rw [hy] at hn; linear_combination hn
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide : Odd 3) hcube
  have hp : 0 < u := by
    by_contra! hl
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hl]
  have hlt : u < v := by
    by_contra! hle
    have := pow_le_pow_left₀ (show 0 ≤ v by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) h.le]) hle 3
    omega
  have hnext := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ u+1) (show u+1 ≤ v by omega) 3
  nlinarith [sq_nonneg u]

/-- The odd denominator in this exact fundamental solution has just one of the
two base primes. Its lower neighbor has two prime factors. -/
theorem short_example :
    ∃ f : Solution₁ 100861871, IsFundamental f ∧ f.x=9169260 ∧ f.y=913 ∧
      Odd f.y ∧ Int.gcd f.y 100861871=11 ∧ ¬ (100861871 : ℤ) ∣ f.y := by
  let s : Solution₁ 100861871 := Solution₁.mk 9169260 913 (by decide)
  -- The first coordinate is below the x-coordinate of any second or higher power
  -- of a positive solution. Equivalently a smaller positive solution would lie
  -- strictly between sqrt(D) and the integer just above it after scaling.
  have hd : (100861871 : ℤ) = 10043^2+22 := by decide
  have hmin : IsFundamental s := by
    refine ⟨by decide, by decide, ?_⟩
    intro z hz
    let v := |z.y|
    have hv : 0 < v := abs_pos.mpr (Solution₁.y_ne_zero_of_one_lt_x hz)
    have hzv : z.x^2 = 1+100861871*v^2 := by simpa [v, sq_abs] using z.prop_x
    by_contra! hlt
    change z.x < 9169260 at hlt
    have hbound : v < 913 := by
      by_contra! h
      have h1 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 913) h 2
      have h2 := mul_pos (show 0 < 9169260-z.x by omega) (show 0 < 9169260+z.x by omega)
      nlinarith
    have hlo : 10043*v < z.x := by
      by_contra! h
      have h1 := pow_le_pow_left₀ (by omega : 0 ≤ z.x) h 2
      nlinarith [sq_pos_of_pos hv]
    have hhi : z.x < 10043*v+1 := by
      by_contra! h
      have h1 := pow_le_pow_left₀ (by omega : 0 ≤ 10043*v+1) h 2
      have h2 := mul_pos hv (show 0 < 20086-22*v by omega)
      nlinarith
    omega
  exact ⟨s,hmin,rfl,rfl,by decide,by decide,by decide⟩

/-- The table in Reinhart (2024), L1, with the additional prime from
Reinhart (2025), Theorem 2.3. This is a finite list, with no completeness axiom. -/
def published : List ℕ := [
  46,430,1817,58254,209991,1752299,3124318,4099215,5374184665,6459560882,
  16466394154,20565608894,25666082990,117477414815,125854178626,1004569189366,
  1188580642033,15826129757609,18803675974841,20256129307923,39028039587479,
  331914313984493]

theorem published_mod_four : published.filter (fun d => decide (10^8<d ∧ d%4=3)) =
    [117477414815,20256129307923,39028039587479] := by decide

private theorem large_prime : Nat.Prime 39028039587479 := by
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

/-- None of the published values in the relevant class above 10^8 is a
product of two primes. The two composite entries have four prime factors. -/
theorem no_published_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hbig : 10^8 < p*r) (hmod : p*r%4=3) : p*r ∉ published := by
  intro hmem
  have hlist : p*r ∈ published.filter (fun d => decide (10^8<d ∧ d%4=3)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true (show 10^8<p*r ∧ p*r%4=3 from ⟨hbig,hmod⟩)⟩
  rw [published_mod_four] at hlist
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  have noThree (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (da : a ∣ p*r) (db : b ∣ p*r) (dc : c ∣ p*r) : False := by
    have side {k : ℕ} (hk : k.Prime) (ht : k ∣ p*r) : k=p ∨ k=r :=
      (hk.dvd_mul.mp ht).imp (Nat.prime_dvd_prime_iff_eq hk hp).mp
        (Nat.prime_dvd_prime_iff_eq hk hr).mp
    rcases side ha da with h|h <;> rcases side hb db with h'|h' <;>
      rcases side hc dc with h''|h'' <;> omega
  rcases hlist with h|h|h
  · apply noThree 5 73 739 <;> first | (rw [h]; decide) | norm_num
  · apply noThree 3 569 2659 <;> first | (rw [h]; decide) | norm_num
  · have hf : (p*r).Prime := h ▸ large_prime
    exact Nat.not_prime_mul hp.ne_one hr.ne_one hf

end A113609.Followup
