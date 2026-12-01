import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

/-! # A113609: obstructions from positive solutions of Pell's equation -/

namespace A113609

open Pell

/-- Real coordinate of the nth power of a norm-one element with real coordinate u. -/
private def tracePower (u : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => u
  | n + 2 => 2 * u * tracePower u (n + 1) - tracePower u n

private theorem x_pow_trace {D : ℤ} (z : Solution₁ D) (n : ℕ) :
    (z ^ n).x = tracePower z.x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePower]
  | one => simp [tracePower]
  | more n h₀ h₁ =>
    rw [show tracePower z.x (n + 2) =
      2 * z.x * tracePower z.x (n + 1) - tracePower z.x n from rfl, ← h₀, ← h₁]
    simp only [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
    linear_combination -((z ^ n).x) * z.prop

private theorem trace_neg (u : ℤ) (n : ℕ) :
    tracePower (-u) n = (-1 : ℤ) ^ n * tracePower u n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePower]
  | one => simp [tracePower]
  | more n h₀ h₁ =>
    change 2 * (-u) * tracePower (-u) (n+1) - tracePower (-u) n =
      (-1 : ℤ) ^ (n+2) * (2 * u * tracePower u (n+1) - tracePower u n)
    rw [h₀, h₁]
    simp only [pow_succ]
    ring

/-- The first-order expansion at 1, with an integral remainder. -/
private theorem trace_expansion (u : ℤ) (n : ℕ) :
    ∃ k : ℤ, tracePower u n = 1 + (n : ℤ)^2 * (u - 1) + (u - 1)^2 * k := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [tracePower]⟩
  | one => exact ⟨0, by simp [tracePower]⟩
  | more n h₀ h₁ =>
    obtain ⟨b, hb⟩ := h₀
    obtain ⟨c, hc⟩ := h₁
    refine ⟨2 * u * c - b + 2 * ((n : ℤ) + 1)^2, ?_⟩
    change 2 * u * tracePower u (n+1) - tracePower u n = _
    rw [hb, hc]
    push_cast
    ring

private theorem trace_lt_succ {u : ℤ} (hu : 1 < u) (n : ℕ) :
    1 ≤ tracePower u n ∧ tracePower u n < tracePower u (n+1) := by
  induction n with
  | zero => simpa [tracePower] using hu
  | succ n ih =>
    refine ⟨by omega, ?_⟩
    change tracePower u (n+1) < 2 * u * tracePower u (n+1) - tracePower u n
    nlinarith [mul_nonneg (show 0 ≤ u - 1 by omega)
      (show 0 ≤ tracePower u (n+1) by omega)]

private theorem prime_dvd_factor {p a : ℕ} (hp : p.Prime) {v : ℤ}
    (hv : 1 < v) (hd : v ∣ (p : ℤ)^a) : (p : ℤ) ∣ v := by
  lift v to ℕ using (by omega : 0 ≤ v) with v
  have hd' : v ∣ p^a := by exact_mod_cast hd
  obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have hrp := hr.dvd_of_dvd_pow (dvd_trans hrdiv hd')
  have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  subst r
  exact_mod_cast hrdiv

private theorem prime_dvd_slope {p a n : ℕ} (hp : p.Prime) {v k : ℤ}
    (hv : 1 < v) (hlarge : v < (p : ℤ)^a)
    (he : (p : ℤ)^a = v * ((n : ℤ)^2 + v * k)) : p ∣ n := by
  let c := (n : ℤ)^2 + v * k
  have hc : 1 < c := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ v by omega)
    change (p : ℤ)^a = v * c at he
    linarith
  have hvp := prime_dvd_factor hp hv (Dvd.intro _ he.symm)
  have hcp := prime_dvd_factor hp hc (show c ∣ (p : ℤ)^a from ⟨v, he.trans (mul_comm _ _)⟩)
  have hsq : (p : ℤ) ∣ (n : ℤ)^2 := by
    have hdiff := dvd_sub hcp (dvd_mul_of_dvd_left hvp k)
    dsimp only [c] at hdiff
    simpa only [add_sub_cancel_right] using hdiff
  exact hp.dvd_of_dvd_pow (by exact_mod_cast hsq : p ∣ n^2)

/-- A positive Pell solution with even midpoint and distinct odd prime-power
neighbors is the fundamental solution, provided D > 3. -/
theorem fundamental_of_neighbors {D : ℤ} (hD : 3 < D) (s : Solution₁ D)
    (hx : 1 < s.x) (hy : 0 < s.y) (hEven : Even s.x)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hl : s.x - 1 = (p : ℤ)^a) (hr : s.x + 1 = (q : ℤ)^b) :
    IsFundamental s := by
  obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare (show 0 < D by omega)
    (Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, hn⟩ := hf.eq_pow_of_nonneg (by omega : 0 < s.x) hy.le
  by_cases hn1 : n = 1
  · simpa [hn1, hn] using hf
  obtain ⟨r, hprime, k, hnk⟩ := Nat.exists_prime_and_dvd hn1
  let z := f ^ k
  have hsz : s = z ^ r := by
    rw [hn, hnk, Nat.mul_comm, pow_mul]
  have hk : k ≠ 0 := by
    rintro rfl
    simp [z] at hsz
    simp [hsz] at hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have zxpos := Solution₁.x_pow_pos hf.x_pos (j+1)
  have zypos := Solution₁.y_pow_succ_pos hf.x_pos hf.2.1 j
  change 0 < z.x at zxpos
  change 0 < z.y at zypos
  have zu : 2 < z.x := by
    have hs := z.prop_x
    have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z.y^2 by nlinarith)
      (show 0 ≤ D by omega)
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 2-z.x by omega) (show 0 ≤ 2+z.x by omega)]
  have htr : tracePower z.x r = s.x := (x_pow_trace z r).symm.trans (congrArg Solution₁.x hsz.symm)
  by_cases hr2 : r = 2
  · obtain ⟨e, he⟩ := hEven
    rw [hr2] at htr
    change 2 * z.x * z.x - 1 = s.x at htr
    rw [show 2 * z.x * z.x = 2 * (z.x * z.x) by ring] at htr
    omega
  have hro := hprime.odd_of_ne_two hr2
  have hmono := strictMono_nat_of_lt_succ (fun i => (trace_lt_succ (by omega : 1 < z.x) i).2)
  have hlt := hmono (show 1 < r from hprime.one_lt)
  change z.x < tracePower z.x r at hlt
  rw [htr] at hlt
  obtain ⟨u, hu⟩ := trace_expansion z.x r
  rw [htr] at hu
  have hpr : p ∣ r := prime_dvd_slope hp (by omega : 1 < z.x - 1) (by omega)
    (by rw [← hl]; linear_combination hu : (p : ℤ)^a =
      (z.x-1) * ((r : ℤ)^2 + (z.x-1)*u))
  obtain ⟨v, hv⟩ := trace_expansion (-z.x) r
  rw [trace_neg, hro.neg_one_pow, htr] at hv
  have hqr : q ∣ r := prime_dvd_slope hq (by omega : 1 < z.x + 1) (by omega)
    (by rw [← hr]; linear_combination -hv : (q : ℤ)^b =
      (z.x+1) * ((r : ℤ)^2 + (z.x+1)*(-v)))
  exact (hpq (((Nat.prime_dvd_prime_iff_eq hp hprime).mp hpr).trans
    ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hqr).symm)).elim

end A113609
