import MirrorArithmetic

/-! A lower bound on the prime power, proved without an external exponent estimate. -/
namespace A113609.Mirror
open OddUpper

/-- The common modulus including W and the twelve auxiliary primes. -/
abbrev K : ℕ := bothMod

theorem modulus_value : K=11896816755526119775342820652038326727542920 := by decide

theorem class_facts {p r : ℕ} (hr : r.Prime) (lp : p ≡ K-1 [MOD K])
    (ur : r ≡ 1 [MOD K]) : K∣p+1 ∧ K∣r-1 ∧ 100≤p ∧ 100≤r := by
  have dp := Nat.modEq_zero_iff_dvd.mp ((lp.add_right 1).trans (by decide : K-1+1 ≡ 0 [MOD K]))
  have dr := (Nat.modEq_iff_dvd' hr.one_le).mp ur.symm
  have pmin := Nat.le_of_dvd (by omega : 0<p+1) dp
  have hr2 := hr.two_le
  have rmin := Nat.le_of_dvd (by omega : 0<r-1) dr
  have big : 101≤K := by decide
  omega

private lemma growth {x n : ℕ} (hx : 100≤x) (hn : 3≤n) :
    n^3*x^3 ≤ 27*x^n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have step : (n+1)^3 ≤ x*n^3 := calc
      (n+1)^3 ≤ (2*n)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc (n+1)^3*x^3 ≤ x*(n^3*x^3) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (x^3) step
         _ ≤ x*(27*x^n) := Nat.mul_le_mul_left _ ih
         _ = _ := by rw [pow_succ]; ring

private lemma cube_control {x n : ℕ} (hx : 100≤x) (hn : 3≤n) :
    (100*(n*(x+1)))^3 ≤ 303^3*x^n := by
  have scale : 100*(x+1) ≤ 101*x := by omega
  calc (100*(n*(x+1)))^3 = n^3*(100*(x+1))^3 := by ring
       _ ≤ n^3*(101*x)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
       _ = 101^3*(n^3*x^3) := by ring
       _ ≤ 101^3*(27*x^n) := Nat.mul_le_mul_left _ (growth hx hn)
       _ = _ := by ring

/-- Replace the fixed modulus by any actual common divisor of the two neighbours. -/
theorem adaptive_sixth_power {p r a b g : ℕ} (hp : 100≤p) (hr : 100≤r)
    (ha : 3≤a) (hb : 3≤b) (oa : Odd a) (dp : g∣p+1) (dr : g∣r-1)
    (gap : p^a+2=r^b) : 100^3*g^6 ≤ 303^3*r^b := by
  have bound := adaptive_gap hp hr (by omega) oa dp dr gap
  have h : (100*(g^2))^3 ≤ 303^3*r^b := by
    rcases le_max_iff.mp bound with hl | hu
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 hl) 3).trans
        ((cube_control hp ha).trans (Nat.mul_le_mul_left _ (by omega)))
    · have hu' := hu.trans (Nat.mul_le_mul_left b (show r-1≤r+1 by omega))
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 hu') 3).trans (cube_control hr hb)
  calc 100^3*g^6 = (100*g^2)^3 := by ring
       _ ≤ _ := h

theorem lower_power_gt {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lp : p ≡ K-1 [MOD K]) (ur : r ≡ 1 [MOD K]) (ha : 2≤a) (hb : 2≤b)
    (gap : p^a+2=r^b) (ob : Odd b) : 10^257 < p^a := by
  obtain ⟨dp,dr,pl,rl⟩ := class_facts hr lp ur
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have a3 : 3≤a := by obtain ⟨j,hj⟩ := oa; omega
  have b3 : 3≤b := by obtain ⟨j,hj⟩ := ob; omega
  have h := adaptive_sixth_power pl rl a3 b3 oa dp dr gap
  rw [←gap] at h
  have comp : 303^3*(10^257+2)<100^3*K^6 := by decide +kernel
  by_contra! hn
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 2)))) comp

/-- No fixed additional finite collection of moduli rules out this class using
only the gap congruences, even with both exponents specified in advance. -/
theorem simultaneous_local_survivors (m B : ℕ) (hm : 0 < m) :
    ∃ p>B, ∃ r>p, p.Prime ∧ r.Prime ∧ p ≡ K-1 [MOD K] ∧ r ≡ 1 [MOD K] ∧
      ∀ a b : ℕ, Odd a → p^a+2 ≡ r^b [MOD m] := by
  let N := K*m
  have kn : K∣N := dvd_mul_right _ _
  have mn : m∣N := dvd_mul_left _ _
  have hn : N≠0 := Nat.mul_ne_zero (by decide : K≠0) hm.ne'
  have cp : (N-1).Coprime N := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hj]; simp
  obtain ⟨p,hp,pp,hpN⟩ := Nat.forall_exists_prime_gt_and_modEq B hn cp
  obtain ⟨r,hr,pr,hrN⟩ := Nat.forall_exists_prime_gt_and_modEq p hn (Nat.coprime_one_left N)
  have shift : N-1+1=N := by omega
  have pd := Nat.modEq_zero_iff_dvd.mp ((hpN.add_right 1).trans
    (show N-1+1 ≡ 0 [MOD N] by rw [shift]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have k0 : K-1+1=K := by decide
  have lp : p ≡ K-1 [MOD K] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [k0]
    exact (Nat.modEq_zero_iff_dvd.mpr (kn.trans pd)).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have ppz : (p:ZMod m)=-1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr (mn.trans pd))
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have rrz : (r:ZMod m)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hrN.of_dvd mn)
  refine ⟨p,hp,r,hr,pp,pr,lp,hrN.of_dvd kn,fun a b oa => ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ppz,rrz,oa.neg_one_pow,one_pow]
  ring

end A113609.Mirror
