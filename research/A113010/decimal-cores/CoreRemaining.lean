import CoreClassification
import SixCoreSuffix

/-! Five exact digit-sum equalities remain from the one-digit-core table. -/
namespace A113010Gap.CoreBounds

def remainingPairs : List (ℕ × ℕ) := [(2,411),(3,145),(4,35),(6,301),(6,1264)]

private theorem mem_remaining {u k : ℕ} (hl : 2≤u) (hu : u≤9) :
    (u,k) ∈ remainingPairs ↔
      k ∈ keptShifts u ∧ (u,k)≠(5,1) ∧ (u,k)≠(6,9) := by
  interval_cases u <;> simp [remainingPairs,keptShifts]
  omega

private theorem no_five_one :
    ¬ ∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^1*5 := by
  intro h
  have he := (retained_fixed_iff (u:=5) (k:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp h
  have hx : exponentAt 5 1 = 29 := by decide +kernel
  rw [hx] at he
  exact (by decide +kernel : digitSum (5^29)≠29) he

private theorem no_six_nine :
    ¬ ∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^9*6 := by
  intro h
  have he := (retained_fixed_iff (u:=6) (k:=9) (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp h
  have hx : exponentAt 6 9 = 613612926 := by decide +kernel
  rw [hx] at he
  exact (Nat.ne_of_gt Certificate.six_core_exceeds) he

/-- An exact condition on the remaining five powers. This statement asserts neither
existence nor nonexistence for any of the five equalities. -/
theorem remaining_fixed_iff {u k : ℕ} (hl : 2≤u) (hu : u≤9) (hk : 0<k) (hk' : k≤2000) :
    (∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^k*u) ↔
      (u,k) ∈ remainingPairs ∧ digitSum (u^(exponentAt u k))=exponentAt u k := by
  constructor
  · rintro h
    obtain ⟨n,hf,hd⟩ := h
    have hm := (retained_of_fixed hl hu hk hk' hf hd).1
    have h5 : (u,k)≠(5,1) := by
      intro hp
      have huv : u=5 := congrArg Prod.fst hp
      have hkv : k=1 := congrArg Prod.snd hp
      subst u; subst k
      exact no_five_one ⟨n,hf,hd⟩
    have h6 : (u,k)≠(6,9) := by
      intro hp
      have huv : u=6 := congrArg Prod.fst hp
      have hkv : k=9 := congrArg Prod.snd hp
      subst u; subst k
      exact no_six_nine ⟨n,hf,hd⟩
    exact ⟨(mem_remaining hl hu).mpr ⟨hm,h5,h6⟩,(retained_fixed_iff hl hu hk hk' hm).mp ⟨n,hf,hd⟩⟩
  · rintro ⟨hm,he⟩
    exact (retained_fixed_iff hl hu hk hk' ((mem_remaining hl hu).mp hm).1).mpr he

end A113010Gap.CoreBounds

