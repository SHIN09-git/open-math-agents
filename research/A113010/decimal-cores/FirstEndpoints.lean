import EndpointVerification
import LowerEndpointCheck
import UpperEndpointCheck

/-! Both endpoints of the first A113010 interval fail the digit-sum equality. -/
namespace A113010Gap

private theorem first_low_base : 10^(10^1) - 10^1 = 9999999990 := by decide
private theorem first_low_exp : 10^(10^1-1) - 1 = 999999999 := by decide
private theorem first_high_base : 10^(10^1) + 13*10^1 + 6 = 10000000136 := by decide
private theorem first_high_exp : 10^(10^1-1) + 13 = 1000000013 := by decide

theorem lower_first_suffix :
    digitSum (999999999^999999999 % 10^225000000) = 1012516709 := by
  exact (Certificate.suffixValue_eq (a:=999999999) (e:=999999999) (k:=225000000)
    (h:=26) (by decide) (by decide)).symm.trans Certificate.lower_numeric

theorem upper_first_suffix :
    digitSum (10000000136^1000000013 % 10^225000000) = 1012512019 := by
  exact (Certificate.suffixValue_eq (a:=10000000136) (e:=1000000013) (k:=225000000)
    (h:=26) (by decide) (by decide)).symm.trans Certificate.upper_numeric

theorem lower_first_excluded {n : ℕ} (hf : OeisA113010.a n = n) :
    (Nat.digits 10 n).length ≠ 9999999990 := by
  have hp : Pass 9999999990 999999999 :=
    (congrArg₂ Pass first_low_base first_low_exp).mp (sieve_gap 1 (by decide)).1
  apply exclude_with_sum (by decide) hp.1 _ hf
  have hstrip : digitSum (9999999990^999999999) = digitSum (999999999^999999999) :=
    (congrArg₂ (fun d s : ℕ => digitSum (d^s) = digitSum (s^s)) first_low_base first_low_exp).mp
      (lower_digitSum 1 (by decide))
  calc
    999999999 < 1012516709 := by decide
    _ = _ := lower_first_suffix.symm
    _ ≤ _ := suffix_le (999999999^999999999) 225000000
    _ = _ := hstrip.symm

theorem upper_first_excluded {n : ℕ} (hf : OeisA113010.a n = n) :
    (Nat.digits 10 n).length ≠ 10000000136 := by
  have hp : Pass 10000000136 1000000013 :=
    (congrArg₂ Pass first_high_base first_high_exp).mp (sieve_gap 1 (by decide)).2.1
  apply exclude_with_sum (by decide) hp.1 _ hf
  calc
    1000000013 < 1012512019 := by decide
    _ = _ := upper_first_suffix.symm
    _ ≤ _ := suffix_le (10000000136^1000000013) 225000000

/-- The 147 consecutive digit lengths in the closed interval are all impossible. -/
theorem first_closed_gap {n : ℕ} (hf : OeisA113010.a n = n) :
    ¬ (9999999990 ≤ (Nat.digits 10 n).length ∧ (Nat.digits 10 n).length ≤ 10000000136) := by
  have hc : ¬ (9999999990 < (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).length < 10000000136) := fixed_point_gap 1 n (by decide) hf
  have hl := lower_first_excluded hf
  have hr := upper_first_excluded hf
  omega

end A113010Gap
