import PrimeCover

/-! # The class number and the positive Pell equation for a fixed lower prime -/
namespace A113609.ClassPell

private theorem even_of_dvd_two_power {b t : ℕ} (hb : 2 ≤ b) (h : 2 * b ∣ 2 ^ t) :
    Even b := by
  have hd : b ∣ 2 ^ t := (dvd_mul_left b 2).trans h
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  cases k with
  | zero => simp_all
  | succ j => rw [hk]; exact even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))

/-- If the class-number restriction leaves only powers of two for b, one
positive Pell point whose second coordinate is not divisible by p suffices. -/
theorem two_power_pell_test {p r b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hne : p ≠ r) (hb : 2 ≤ b) (classBound : 2 * b ∣ 2 ^ t)
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (norm : x ^ 2 - (p : ℤ) * y ^ 2 = 1)
    (hy' : ¬ (p : ℤ) ∣ y) (i : ℕ) : p ^ (2 * i + 3) + 2 ≠ r ^ b := by
  intro gap
  obtain ⟨j, hj⟩ := even_of_dvd_two_power hb classBound
  have hB : b = 2 * (j - 1) + 2 := by omega
  exact hy' (GeneralGap.upper_square_pell hp hr hp3 hne (hB ▸ gap) hx hy norm)

/-- Apply the test directly to the group-order theorem, with exactly its
quadratic-ring representation hypothesis. -/
theorem two_group_obstruction {G : Type*} [Group G] [Finite G]
    {p r b t i : ℕ} (hp : p.Prime) (hr : r.Prime) (hp3 : 3 < p) (hr2 : 2 < r)
    (hne : p ≠ r) (hb : 2 ≤ b) (hcard : Nat.card G = 2 ^ t)
    {g z : G} (hz : z ^ 2 = 1) (hnz : z ≠ 1) (hgb : g ^ b = z)
    (rep : ∀ k : ℕ, 0 < k → g ^ k = z →
      ∃ u v : ℤ, ¬ (r : ℤ) ∣ v ∧ (r : ℤ)^k = (p : ℤ) * u^2 + 2 * v^2)
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (norm : x^2 - (p : ℤ) * y^2 = 1)
    (hy' : ¬ (p : ℤ) ∣ y) : p^(2*i+3)+2 ≠ r^b := by
  intro gap
  have gorder := GeneralGap.exact_order hp hr (by omega) hr2 hne (i+1)
    (show p^(2*(i+1)+1)+2=r^b by simpa [show 2*(i+1)+1=2*i+3 by omega] using gap)
    hz hnz hgb rep
  have hd : 2*b ∣ 2^t := gorder ▸ hcard ▸ orderOf_dvd_natCard g
  exact two_power_pell_test hp hr hp3 hne hb hd hx hy norm hy' i gap

/-- Bound the leading coefficient of a reduced form [A,2u,C] of
discriminant −8p, using u equal to half the absolute middle coefficient. -/
theorem reduced_bound {p A u C : ℕ} (hu : 2*u ≤ A) (hAC : A ≤ C)
    (disc : A*C = u*u + 2*p) : 3*A^2 ≤ 8*p := by
  nlinarith only [Nat.mul_le_mul hu hu, Nat.mul_le_mul_left A hAC, disc]

private def formWeight (p A u : ℕ) : ℕ :=
  let v := u*u + 2*p
  if v%A=0 ∧ A*A≤v then
    if u=0 ∨ 2*u=A ∨ A*A=v then 1 else 2
  else 0

/-- Count both signs of the middle coefficient, retaining only its
nonnegative sign at a reduction boundary. The upper bound on A is inclusive. -/
def reducedCount (p bound : ℕ) : ℕ :=
  ((List.range bound).map fun j =>
    let A := j+1
    ((List.range (A/2+1)).map (formWeight p A)).sum).sum

theorem leading_330623 {A u C : ℕ} (hu : 2*u ≤ A) (hAC : A ≤ C)
    (disc : A*C = u*u + 2*330623) : A ≤ 938 := by
  have h := reduced_bound hu hAC disc
  by_contra! hn
  have lo : 939 ≤ A := by omega
  nlinarith only [h,Nat.mul_le_mul lo lo]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem count_330623 : reducedCount 330623 938 = 512 := by decide +kernel

theorem pell_point_330623 : Nat.Prime 330623 ∧ 330623 % 24 = 23 ∧
    (330624 : ℤ)^2 - 330623 * 575^2 = 1 ∧ ¬ (330623 : ℤ) ∣ 575 := by
  refine ⟨by norm_num, by decide, by decide, by decide⟩

/-- The class-number input is expressed explicitly as the reduced-form count.
Its identification with the number-field class number is Gauss reduction. -/
theorem excluded_330623 {r a b : ℕ} (hr : r.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (classBound : 2*b ∣ reducedCount 330623 938) : 330623^a+2 ≠ r^b := by
  intro gap
  obtain ⟨hp, _, norm, hy⟩ := pell_point_330623
  have oa := large_gap_odd_lower hp hr (by decide) ha hb gap
  obtain ⟨i, hi⟩ := oa
  have ha' : a = 2*(i-1)+3 := by omega
  have hne : 330623 ≠ r := by
    rintro rfl
    have hd : 330623 ∣ 2 := (Nat.dvd_add_right (dvd_pow_self _ (by omega : a≠0))).mp
      (gap ▸ dvd_pow_self _ (by omega : b≠0))
    exact (by decide : ¬330623∣2) hd
  rw [count_330623] at classBound
  exact two_power_pell_test hp hr (by decide) hne hb (t:=9) classBound
    (by decide : (0:ℤ)<330624) (by decide : (0:ℤ)<575) norm hy (i-1) (ha' ▸ gap)

end A113609.ClassPell
