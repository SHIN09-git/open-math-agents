import ThirdPrime

/-! # A pair beyond the last scanned interval, in a surviving class modulo 600 -/

namespace A113609.ThirdPrime

abbrev frontierBase : ℕ := 46000001558983

private theorem binary_power (a : ZMod frontierBase) (e : ℕ) :
    a^e = npowBinRec e a := by
  change npowRecAuto e a = _
  rw [npowRec_eq_npowBinRec]

/-- Lucas certificate, using 3 and the complete factorization of r − 1. -/
theorem frontier_base_prime : Nat.Prime frontierBase := by
  apply lucas_primality frontierBase (3 : ZMod frontierBase)
  · rw [binary_power]; decide
  · intro q hq hd
    change q ∣ 2*3*17*107*113*181*251*821 at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 251),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 821)] at hd
    rcases hd with ((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> rw [binary_power] <;> decide

theorem frontier_residues :
    frontierBase%600=583 ∧ frontierBase%600 ∈ fiveResidues ∧
    (5 : ZMod frontierBase)^15333333852994=1 ∧
    (4 : ZMod frontierBase)^15333333852994=25123832104082 := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> rw [binary_power] <;> decide

/-- For this pair the modulus-600 condition holds, but the other base
gives a power obstruction modulo r. No Pell coordinates are required. -/
theorem frontier_has_third {x y : ℕ} (hy : Odd y) (hd : 5*frontierBase ∣ y)
    (hn : x^2=1+5*frontierBase*y^2) : HasThird 5 frontierBase y := by
  have h5 := frontier_residues.2.2.1
  have h4 : (4 : ZMod frontierBase)^15333333852994 ≠ 1 := by rw [frontier_residues.2.2.2]; decide
  have hd' := (congrArg (fun d : ℕ => d ∣ y) (Nat.mul_comm 5 frontierBase)).mp hd
  have hn' := hn.trans (congrArg (fun d : ℕ => 1+d*y^2) (Nat.mul_comm 5 frontierBase))
  obtain ⟨q,hq,hqy,hqr,hq5⟩ := third_of_power_test frontier_base_prime (by norm_num : Nat.Prime 5)
    (by decide) (by decide) (by decide) hy hd' hn' (dvd_pow_self frontierBase (by decide : 3≠0)) h5 h4
  exact ⟨q,hq,hqy,hq5,hqr⟩

end A113609.ThirdPrime
