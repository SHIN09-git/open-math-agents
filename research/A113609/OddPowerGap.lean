import GapTwo

/-! # Certificates excluding odd-exponent cases of the gap-two problem -/

namespace A113609

open Pell

private theorem odd_power (p : ℤ) (a : ℕ) :
    p^(2*a+3) = p * (p^(a+1))^2 := by
  rw [show 2*a+3 = (a+1)*2+1 by omega, pow_succ', pow_mul]

private theorem y_dvd_y_pow {D : ℤ} (s : Solution₁ D) (j : ℕ) :
    s.y ∣ (s^j).y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- An odd-odd gap forces the product of the bases to divide the y-coordinate
of *every* positive Pell solution for that product. -/
theorem product_dvd_pell_y {p q m n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    (hgap : p^(2*m+3) + 2 = q^(2*n+3))
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hnorm : x^2 - (p : ℤ)*q*y^2 = 1) :
    (p : ℤ)*q ∣ y := by
  let D : ℤ := (p : ℤ)*q
  let L : ℤ := (p : ℤ)^(2*m+3)
  let Y : ℤ := (p : ℤ)^(m+1) * (q : ℤ)^(n+1)
  have hpz : 2 < (p : ℤ) := by exact_mod_cast hp2
  have hqz : 2 < (q : ℤ) := by exact_mod_cast hq2
  have hlarge : 3 < D := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ)-3 by omega) (show 0 ≤ (q : ℤ)-3 by omega)]
  have hL : 0 < L := by dsimp [L]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hplus : L + 2 = (q : ℤ)^(2*n+3) := by dsimp [L]; exact_mod_cast hgap
  have hsol : (L+1)^2 - D * Y^2 = 1 := by
    have hfac : L * (L+2) = D*Y^2 := by
      rw [hplus]
      dsimp [L, D, Y]
      rw [odd_power, odd_power]
      ring
    nlinarith
  let s : Solution₁ D := Solution₁.mk (L+1) Y hsol
  have hEven : Even s.x := by
    have hOdd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
    exact (hOdd.pow (n := 2*m+3)).add_odd (by decide : Odd (1 : ℤ))
  have hfund : IsFundamental s :=
    fundamental_of_neighbors hlarge s (show 1 < L+1 by omega) hY hEven hp hq hpq
      (show L+1-1 = L by ring) (show L+1+1 = _ by linarith only [hplus])
  let z : Solution₁ D := Solution₁.mk x y hnorm
  obtain ⟨j, hj⟩ := hfund.eq_pow_of_nonneg (show 0 < z.x from hx) (show 0 ≤ z.y from hy.le)
  have hd1 : D ∣ s.y := by
    change (p : ℤ)*q ∣ (p : ℤ)^(m+1) * (q : ℤ)^(n+1)
    exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
  have hd2 : s.y ∣ z.y := hj ▸ y_dvd_y_pow s j
  exact hd1.trans hd2

/-- A divisor of 2t gives an explicit certificate for D=t²+h, with signed h.
The assumptions t,k>0 and t*k+e>0 ensure the exhibited solution is positive.
Here e is the sign (+1 or -1) and h*k=2*t with h>0. -/
theorem near_square_exclusion {p q m n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    {t h k e : ℤ} (hproduct : (p : ℤ)*q = t^2 + e*h)
    (hsign : e^2 = 1) (hfactor : h*k = 2*t) (hk : 0 < k) (hx : 0 < t*k+e)
    (hmod : ¬ (p : ℤ)*q ∣ k) :
    p^(2*m+3) + 2 ≠ q^(2*n+3) := by
  intro hgap
  apply hmod (product_dvd_pell_y hp hq hp2 hq2 hpq hgap hx hk ?_)
  rw [hproduct]
  linear_combination hsign - e * k * hfactor

/-- The sole D in the scan through 10^8 for which the exhibited y is divisible
by D is 209991 = 3*69997. Its two orientations have elementary obstructions. -/
theorem exceptional_pair (m n : ℕ) :
    3^(2*m+3) + 2 ≠ (69997 : ℕ)^(2*n+3) ∧
    69997^(2*m+3) + 2 ≠ (3 : ℕ)^(2*n+3) := by
  constructor
  · intro he
    have hh := congrArg (fun z : ℕ => (z : ZMod 3)) he
    push_cast at hh
    simp only [pow_add, pow_mul, show (3 : ZMod 3)^3 = 0 by decide,
      show (69997 : ZMod 3)^2 = 1 by decide, show (69997 : ZMod 3)^3 = 1 by decide,
      mul_zero, one_pow, mul_one, zero_add] at hh
    exact (by decide : (2 : ZMod 3) ≠ 1) hh
  · intro he
    have hh := congrArg (fun z : ℕ => (z : ZMod 8)) he
    push_cast at hh
    simp only [pow_add, pow_mul, show (3 : ZMod 8)^2 = 1 by decide,
      show (3 : ZMod 8)^3 = 3 by decide, show (69997 : ZMod 8)^2 = 1 by decide,
      show (69997 : ZMod 8)^3 = 5 by decide, one_pow, one_mul] at hh
    exact (by decide : (5 : ZMod 8) + 2 ≠ 3) hh

/-- For odd bases a gap of two forces their product to be 3 modulo 4. -/
theorem product_mod_four {p q m n : ℕ} (hp : Odd p) (hq : Odd q)
    (hgap : p^(2*m+3)+2 = q^(2*n+3)) : (p : ZMod 4)*q = 3 := by
  have sqOdd (a : ℕ) (ha : Odd a) : (a : ZMod 4)^2 = 1 := by
    obtain ⟨u, hu⟩ := ha
    rw [hu]
    push_cast
    generalize (u : ZMod 4) = t
    fin_cases t <;> decide
  have oddPow (a : ℕ) (ha : Odd a) (j : ℕ) : (a : ZMod 4)^(2*j+3) = a := by
    rw [show 2*j+3 = 2*(j+1)+1 by omega, pow_succ, pow_mul, sqOdd a ha, one_pow, one_mul]
  have he := congrArg (fun z : ℕ => (z : ZMod 4)) hgap
  push_cast at he
  rw [oddPow p hp, oddPow q hq] at he
  have tab : ∀ a b : ZMod 4, a^2=1 → a+2=b → a*b=3 := by decide
  exact tab _ _ (sqOdd p hp) he

/-- Odd powers of distinct odd twin primes, in either order, cannot differ
by two when both exponents are at least three. -/
theorem twin_prime_bases {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (htwin : p+2=q ∨ q+2=p) :
    p^(2*m+3)+2 ≠ q^(2*n+3) := by
  intro hg
  have hpz : 2 < (p : ℤ) := by exact_mod_cast hp2
  have hqz : 2 < (q : ℤ) := by exact_mod_cast hq2
  have hlarge : 1 < (p : ℤ)*q := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ)-3 by omega) (show 0 ≤ (q : ℤ)-3 by omega)]
  have hne : p ≠ q := by rcases htwin with ht | ht <;> omega
  have hnorm : ∃ x : ℤ, 0 < x ∧ x^2 - (p : ℤ)*q*1^2 = 1 := by
    rcases htwin with ht | ht
    · have hz : (p : ℤ)+2=q := by exact_mod_cast ht
      exact ⟨p+1, by omega, by rw [← hz]; ring⟩
    · have hz : (q : ℤ)+2=p := by exact_mod_cast ht
      exact ⟨q+1, by omega, by rw [← hz]; ring⟩
  obtain ⟨x, hx, h⟩ := hnorm
  have hd := product_dvd_pell_y hp hq hp2 hq2 hne hg hx (by decide : (0 : ℤ)<1) h
  exact (not_le_of_gt hlarge) (Int.le_of_dvd (by decide : (0 : ℤ)<1) hd)

/-- D=t²±2 with t≥3 never occurs as the product of the bases of an odd-odd gap. -/
theorem two_from_square {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q) {t e : ℤ}
    (ht : 3 ≤ t) (he : e=1 ∨ e= -1) (hD : (p : ℤ)*q=t^2+2*e) :
    p^(2*m+3)+2 ≠ q^(2*n+3) := by
  have hsmall : t < (p : ℤ)*q := by
    rw [hD]
    rcases he with rfl | rfl <;> nlinarith [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ t+2 by omega)]
  apply near_square_exclusion hp hq hp2 hq2 hpq (t := t) (h := 2) (k := t) (e := e)
  · rw [hD]; ring
  · rcases he with rfl | rfl <;> decide
  · rfl
  · omega
  · rcases he with rfl | rfl <;> nlinarith [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ t+2 by omega)]
  · exact fun h => (not_le_of_gt hsmall) (Int.le_of_dvd (by omega) h)


/-- A non-twin example above the numerical cutoff, in the orientation
compatible with the gap modulo 8. Here D = 10001² - 2. -/
theorem example_above_bound (m n : ℕ) :
    29759^(2*m+3)+2 ≠ (3361 : ℕ)^(2*n+3) := by
  apply two_from_square (t := 10001) (e := -1)
  all_goals norm_num

end A113609
