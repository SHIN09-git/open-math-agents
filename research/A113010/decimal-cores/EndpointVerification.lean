import EndpointDigits
import DecimalCertificate

/-! Proof that the executable digit count computes the mathematical digit sum of the suffix. -/
namespace A113010Gap.Certificate

attribute [local irreducible] fourDigits fourDigitTable

theorem sumPlan_correct (h : ℕ) :
    (sumPlan h).1 = 10^(4*2^h) ∧
    ∀ n < (sumPlan h).1, (sumPlan h).2 n = digitSum n := by
  induction h with
  | zero =>
    simp only [sumPlan]
    exact ⟨by decide, fun n hn => @fourDigits_eq n hn⟩
  | succ h ih =>
    obtain ⟨hM,hf⟩ := ih
    let m := (sumPlan h).1
    have hm : m = 10^(4*2^h) := hM
    have hu : (sumPlan (h+1)).1 = m*m := rfl
    have hmpos : 0 < m := by rw [hm]; positivity
    refine ⟨?_, ?_⟩
    · rw [hu,hm,← pow_add]
      congr 1
      rw [pow_succ]
      omega
    · intro n hn
      rw [hu] at hn
      change (if n=0 then 0 else (sumPlan h).2 (n%m) + (sumPlan h).2 (n/m)) = digitSum n
      split
      next hz => simp [hz,digitSum]
      next =>
        rw [hf (n%m) (Nat.mod_lt _ hmpos), hf (n/m) ((Nat.div_lt_iff_lt_mul hmpos).2 hn)]
        rw [hm, digitSum_split]

theorem suffixValue_eq {a e k h : ℕ} (he : e < 2^32) (hk : k ≤ 4*2^h) :
    suffixValue a e k h = digitSum (a^e % 10^k) := by
  rw [suffixValue, powerMod_eq _ _ _ _ he]
  apply (sumPlan_correct h).2
  rw [(sumPlan_correct h).1]
  exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hk)

end A113010Gap.Certificate
