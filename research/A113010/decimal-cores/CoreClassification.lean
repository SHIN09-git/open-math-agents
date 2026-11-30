import CoreRates
import CoreSieve
import DecimalLift

/-! A complete table for the 16000 lengths u*10^k with 2 ≤ u ≤ 9 and 1 ≤ k ≤ 2000. -/
namespace A113010Gap.CoreBounds

def keptShifts : ℕ → List ℕ
  | 2 => [411]
  | 3 => [145]
  | 4 => [35]
  | 5 => [1]
  | 6 => [9,301,1264]
  | _ => []

def exponentAt (u k : ℕ) := lastExp (10^k*u) Qgrid (k*Qgrid+rateNumber u)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem runRows : ∀ r : Fin 8, ∀ i : Fin 2000,
    rowTest (r.val+2) Qgrid (rateNumber (r.val+2)) (i.val+1) (keptShifts (r.val+2)) := by
  decide +kernel

theorem core_table {u k : ℕ} (s : ℕ) (hl : 2≤u) (hu : u≤9) (hk : 0<k) (hk' : k≤2000) :
    Pass (10^k*u) s ↔ k ∈ keptShifts u ∧ s=exponentAt u k := by
  have hrow := runRows ⟨u-2,by omega⟩ ⟨k-1,by omega⟩
  change rowTest (u-2+2) Qgrid (rateNumber (u-2+2)) (k-1+1) (keptShifts (u-2+2)) at hrow
  rw [show u-2+2=u by omega,show k-1+1=k by omega] at hrow
  exact row_exact (by unfold Qgrid; positivity) hk hl (one_digit_rate hl hu) hrow

theorem retained_fixed_iff {u k : ℕ} (hl : 2≤u) (hu : u≤9) (hk : 0<k) (hk' : k≤2000)
    (hm : k ∈ keptShifts u) :
    (∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^k*u) ↔
      digitSum (u^(exponentAt u k))=exponentAt u k := by
  have h10 : 10 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have hd : 10 ≤ 10^k*u := h10.trans (by simpa using (Nat.mul_le_mul_left (10^k) (show 1≤u by omega)))
  exact fixed_length_iff_core_sum (by omega) hd ((core_table _ hl hu hk hk').mpr ⟨hm,rfl⟩).1

theorem retained_of_fixed {u k n : ℕ} (hl : 2≤u) (hu : u≤9) (hk : 0<k) (hk' : k≤2000)
    (hf : OeisA113010.a n=n) (hd : (Nat.digits 10 n).length=10^k*u) :
    k ∈ keptShifts u ∧ digitSum n=exponentAt u k := by
  have hn : n ≠ 0 := by rintro rfl; simp [OeisA113010.a_0] at hf
  change (Nat.digits 10 n).length ^ digitSum n = n at hf
  rw [hd] at hf
  apply (core_table _ hl hu hk hk').mp
  constructor
  · rw [hf,← hd]
    exact ⟨Nat.base_pow_length_digits_le 10 n (by decide) hn,Nat.lt_base_pow_length_digits (by decide)⟩
  · rw [hf]
    exact Nat.modEq_nine_digits_sum n

end A113010Gap.CoreBounds

