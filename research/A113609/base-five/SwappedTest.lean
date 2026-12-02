import ThirdPrime

/-! # Certificates for the swapped modular power test -/
namespace A113609.BaseFive

open A113609.ThirdPrime

/-- One cubic witness for each of the eight residue classes, in the same order. -/
def cubicPrimes : List ℕ := [1303, 3727, 823, 1447, 367, 1063, 487, 4783]

theorem cubic_residues : cubicPrimes.map (· % 600) = fiveResidues := by decide

private theorem binary_power {n : ℕ} (a : ZMod (n+1)) (e : ℕ) :
    a^e = npowBinRec e a := by
  change npowRecAuto e a = _
  rw [npowRec_eq_npowBinRec]

theorem cubic_certificates {r : ℕ} (h : r ∈ cubicPrimes) :
    r.Prime ∧ 3∣r-1 ∧ (5:ZMod r)^((r-1)/3)=1 ∧ (4:ZMod r)^((r-1)/3)≠1 := by
  simp only [cubicPrimes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨by norm_num,by decide,?_,?_⟩ <;> rw [binary_power] <;> decide

/-- Apply the swapped power test with exponent (r−1)/3 to a Pell denominator. -/
theorem third_from_cubic_test {r x y : ℕ} (hr : r.Prime) (hr5 : 5<r)
    (h5 : (5:ZMod r)^((r-1)/3)=1) (h4 : (4:ZMod r)^((r-1)/3)≠1)
    (hy : Odd y) (hd : 5*r∣y) (hn : x^2=1+5*r*y^2) : HasThird 5 r y := by
  have hd' : r*5∣y := by rwa [Nat.mul_comm]
  have hn' : x^2=1+r*5*y^2 := by rwa [Nat.mul_comm r 5]
  obtain ⟨q,hq,hqy,hqr,hq5⟩ := third_of_power_test hr (by decide : Nat.Prime 5)
    (by omega) (by decide) (by omega) hy hd' hn' (dvd_pow_self r (by decide : 3≠0)) h5 h4
  exact ⟨q,hq,hqy,hq5,hqr⟩

theorem residues_4783 :
    (5:ZMod 4783)^1594=1 ∧ (4:ZMod 4783)^1594=3037 := by
  constructor <;> rw [binary_power] <;> decide

/-- The signed condition itself holds at 2383 cubed, with an odd exponent. -/
theorem signed_power_2383 : Nat.Prime 2383 ∧ 2383%600=583 ∧
    (5:ZMod (2383^3))^4625356335 = -2 := by
  refine ⟨by norm_num,by decide,?_⟩
  rw [binary_power]
  decide

/-- No choice of exponent or divisor of 2383 cubed can produce a witness
of the form 5^t=1, 4^t≠1 used in the swapped power test. -/
theorem no_swapped_witness_2383 {M : ℕ} (hM : M∣2383^3) (t : ℕ)
    (ht : (5:ZMod M)^t=1) : (4:ZMod M)^t=1 := by
  have h : (5:ZMod (2383^3))^(4625356335*2)=4 := by
    rw [pow_mul, signed_power_2383.2.2]
    decide
  have hm := congrArg (ZMod.castHom hM (ZMod M)) h
  have h4 : (5:ZMod M)^(4625356335*2)=4 := by simpa only [map_pow,map_ofNat] using hm
  rw [← h4, pow_right_comm, ht, one_pow]

end A113609.BaseFive
