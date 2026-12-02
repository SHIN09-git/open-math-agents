import MinusOneCover

/-! # Removing the modulus 19 by bounding the even upper exponents -/

namespace A113609.MinusOne

def fiveSeed : ℕ := 123089985564278380932255603119
def quadraticExponent : ℕ := 40^80 * 2^22
def quadraticHeight (a : ℕ) : ℕ := 12^(112*a^3) * 2^(64*a^2)

/-- The specializations of Theorems 2.3 and 2.1 to T²−2 and T³+2. -/
def QuadraticEstimates : Prop := ∀ Z p a : ℕ, 1<p → 3≤a → Z^2=p^a+2 →
  a≤quadraticExponent ∧ Real.log p ≤ (quadraticHeight a : ℝ)

def CubicEstimates : Prop := ∀ X Y b : ℕ, 1<Y → 5≤b → Odd b → X^3+2=Y^b →
  b≤exponentBound ∧ Real.log X ≤ (heightBound b : ℝ)

theorem five_data : fiveMod=211278323889415190112355134120 ∧
    fiveSeed.Coprime fiveMod ∧ fiveSeed ≡ oldMod-1 [MOD oldMod] ∧
    fiveSeed ≡ seed [MOD fiveMod] := by decide +kernel

/-- For all lower primes beyond the cutoff, an even upper exponent would
give a solution of Z²−2=p^a above the published bound for p. -/
theorem even_upper_bounded (quad : QuadraticEstimates) {p r a b : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hlarge : 25<p) (ha : 2≤a) (hb : 2≤b)
    (even : Even b) (gap : p^a+2=r^b) : p ≤ cutoff exponentBound := by
  obtain ⟨i,hi⟩ := ClassPell.large_gap_odd_lower hp hr hlarge ha hb gap
  obtain ⟨k,hk⟩ := even
  have eq : (r^k)^2=p^a+2 := by rw [←pow_mul, show k*2=b by omega, gap]
  obtain ⟨he,hh⟩ := quad _ _ _ hp.one_lt (by omega) eq
  have he' : quadraticExponent ≤ exponentBound := by decide +kernel
  have hh' : quadraticHeight a ≤ heightBound a := by
    unfold quadraticHeight heightBound
    gcongr <;> norm_num
  exact le_cutoff_of_log (he.trans he') (hh.trans (by exact_mod_cast hh'))

/-- The five extra residues suffice for every prime above the shared cutoff.
The only external inputs are the two polynomial specializations. -/
theorem no_gap_five (quad : QuadraticEstimates) (cub : CubicEstimates) {p : ℕ} (hp : p.Prime)
    (hlarge : max 25 (cutoff exponentBound) < p) (hm : p ≡ fiveSeed [MOD fiveMod]) :
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2 ≠ r^b := by
  intro r a b hr ha hb gap
  have hp25 : 25<p := by omega
  have hg : cutoff exponentBound < p := by omega
  by_cases ev : Even b
  · exact (Nat.not_le_of_gt hg) (even_upper_bounded quad hp hr hp25 ha hb ev gap)
  have ob := Nat.not_even_iff_odd.mp ev
  obtain ⟨⟨k,hk⟩,_,h5⟩ := odd_cube_reduction hp hr hp25 (hm.trans five_data.2.2.2) ha hb ob gap
  have bound := cubic_bound_of_published_inequalities cub
  have hi := bound (p^k) r b hr.one_lt h5 ob (by simpa [hk,pow_mul,Nat.mul_comm 3 k] using gap)
  have lo : p ≤ p^k := Nat.le_pow (by omega : 0<k)
  omega

theorem unbounded_five (quad : QuadraticEstimates) (cub : CubicEstimates) (B : ℕ) :
    ∃ p > max B 100000, p.Prime ∧ p ≡ oldMod-1 [MOD oldMod] ∧ p ≡ fiveSeed [MOD fiveMod] ∧
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2 ≠ r^b := by
  obtain ⟨p,hl,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max B 100000) (cutoff exponentBound))
    (by decide : fiveMod≠0) five_data.2.1
  have hW := (hm.of_dvd (by decide : oldMod∣fiveMod)).trans five_data.2.2.1
  exact ⟨p,by omega,hp,hW,hm,no_gap_five quad cub hp (by omega) hm⟩

end A113609.MinusOne
