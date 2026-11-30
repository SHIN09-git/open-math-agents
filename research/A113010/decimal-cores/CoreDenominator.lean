import CoreDivisor
import CoreClassification

/-! An unbounded exclusion at one-digit primitive cores using the common divisor
of the candidate digit length and digit sum. -/
namespace A113010Gap.CoreBounds

/-- The denominator of d/s when the fraction is written in lowest terms. -/
def reducedDenominator (d s : ℕ) : ℕ := s/(s.gcd d)

private theorem length_grows {s : ℕ} (hs : 2002*s < 10^2001) (k : ℕ) (hk : 2001≤k) :
    (k+1)*s < 10^k := by
  induction k, hk using Nat.le_induction with
  | base => exact hs
  | succ k _ ih =>
    have h := Nat.mul_le_mul_right s (show 1 ≤ k+1 by omega)
    rw [one_mul] at h
    rw [pow_succ,show (k+1+1)*s=(k+1)*s+s by ring]
    omega

private theorem checkedDenoms : ∀ i : Fin 8,
    (keptShifts (i.val+2)).all (fun k => decide (
      (i.val+2=5 ∧ k=1) ∨
        2000 < reducedDenominator (10^k*(i.val+2)) (exponentAt (i.val+2) k))) = true := by
  decide +kernel

/-- The number of decimal zeros k has no upper bound in this theorem. -/
theorem one_digit_denominator {n u k : ℕ} (hu : 2≤u) (hu' : u≤9) (hk : 0<k)
    (hf : OeisA113010.a n=n) (hd : (Nat.digits 10 n).length=10^k*u) :
    2000 < reducedDenominator (Nat.digits 10 n).length (digitSum n) := by
  let s := digitSum n
  let d := 10^k*u
  have hu0 : 0<u := by omega
  have hl := (fixed_iff_lift u s k hu0).mp ⟨n,hf,hd,rfl⟩
  have hs : 0<s := by
    by_contra! hz
    have hh := hl.1
    rw [show s=0 by omega,pow_zero] at hh
    exact (by decide : digitSum 1 ≠ 0) hh
  rw [hd]
  change 2000 < reducedDenominator d s
  by_contra! small
  have bound := (fixed_core_bounds hu0 hu' hf hd small).1
  have hlen : (Nat.digits 10 (u^s)).length ≤ s :=
    (Nat.digits_length_le_iff (by decide) _).mpr (Nat.pow_lt_pow_left (by omega) hs.ne')
  have hten : 10^k ≤ (k+1)*s := calc
    _ ≤ d := by simpa [d] using (Nat.mul_le_mul_left (10^k) hu0)
    _ = k*s+(Nat.digits 10 (u^s)).length := hl.2.symm
    _ ≤ _ := by rw [Nat.add_mul,one_mul]; omega
  have hkmax : k≤2000 := by
    by_contra! h
    have hnum : 2002*(9*2000*9^2000) < 10^2001 := by decide +kernel
    have hx := length_grows ((Nat.mul_le_mul_left 2002 bound).trans_lt hnum) k h
    exact (not_lt_of_ge hten) hx
  obtain ⟨hmk,he⟩ := retained_of_fixed hu hu' hk hkmax hf hd
  have table := checkedDenoms ⟨u-2,by omega⟩
  change (keptShifts (u-2+2)).all _ = true at table
  simp only [show u-2+2=u by omega] at table
  have hpart := of_decide_eq_true (List.all_eq_true.mp table k hmk)
  change (u=5 ∧ k=1) ∨ 2000 < reducedDenominator d (exponentAt u k) at hpart
  rcases hpart with ⟨rfl,rfl⟩ | hbig
  · have he5 : s=29 := he.trans (by decide +kernel : exponentAt 5 1=29)
    have hz := hl.1
    rw [he5] at hz
    exact (by decide +kernel : digitSum (5^29)≠29) hz
  · change s=exponentAt u k at he
    rw [← he] at hbig
    omega

theorem no_unit_shift {n k : ℕ} (hk : 0<k) (hf : OeisA113010.a n=n)
    (hd : (Nat.digits 10 n).length=10^k) : False := by
  let s := digitSum n
  have h := (fixed_iff_lift 1 s k (by decide)).mp ⟨n,hf,by simpa using hd,rfl⟩
  have h1 : s=1 := by
    have he := h.1
    simpa only [one_pow,show digitSum 1=1 by decide] using he.symm
  have he := h.2
  rw [h1,one_pow,show (Nat.digits 10 1).length=1 by decide,mul_one,mul_one] at he
  have hg : ∀ t : ℕ, 1 ≤ t → t+1 < 10^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  exact (ne_of_lt (hg k hk)) he

/-- All possible single-nonzero-leading-digit lengths, with arbitrarily many zeros. -/
theorem single_digit_denominator {n u k : ℕ} (hu : 0<u) (hu' : u≤9) (hk : 0<k)
    (hf : OeisA113010.a n=n) (hd : (Nat.digits 10 n).length=10^k*u) :
    2000 < reducedDenominator (Nat.digits 10 n).length (digitSum n) := by
  by_cases hone : u=1
  · subst u
    exact (no_unit_shift hk hf (by simpa using hd)).elim
  · exact one_digit_denominator (by omega) hu' hk hf hd

end A113010Gap.CoreBounds

