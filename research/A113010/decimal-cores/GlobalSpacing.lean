import FixedPointGaps

/-! Uniform sparsity of possible A113010 digit lengths, without restricting the center. -/
namespace A113010Gap

/-- Over a change of less than k in the base, a length-compatible exponent
cannot increase the value by a factor of ten when the base is at least 10^k. -/
private theorem close_power {k d f s : ℕ} (hk : 0 < k) (hk₀ : 10^k ≤ d)
    (hdf : d < f) (hwin : f < d+k) (hd : Width (d^s) d) :
    f^s < 10*d^s := by
  have h10 : 10 ≤ d := (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k from hk)).trans hk₀
  have hs : k*s < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (calc
    (10:ℕ)^(k*s) = (10^k)^s := pow_mul _ _ _
    _ ≤ d^s := Nat.pow_le_pow_left hk₀ _
    _ < _ := hd.2)
  have hdp : (0:ℝ)<d := by exact_mod_cast (show 0 < d by omega)
  have hfp : (0:ℝ)<f := by exact_mod_cast (show 0 < f by omega)
  have hr := Real.log_le_sub_one_of_pos (div_pos hfp hdp)
  rw [Real.log_div hfp.ne' hdp.ne'] at hr
  have hratio : Real.log (f:ℝ)-Real.log d ≤ ((f:ℝ)-d)/d := by
    rwa [sub_div,div_self hdp.ne']
  have hstep := (le_div_iff₀ hdp).mp hratio
  have hwin' : (f:ℝ) < d+k := by exact_mod_cast hwin
  have hs' : (k:ℝ)*s < d := by exact_mod_cast hs
  have hL : 1 < L := by linarith [log_ten_bounds.1]
  have hsl := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg s : 0 ≤ (s:ℝ))
  have hsf := mul_le_mul_of_nonneg_left (show (f:ℝ)-d ≤ k by linarith)
    (Nat.cast_nonneg s : 0 ≤ (s:ℝ))
  have hdiff : (s:ℝ)*(Real.log f-Real.log d) < 1 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h hdp.le
    linarith only [hmul,hsl,hsf,hs']
  have hh : (f:ℝ)^s < 10*(d:ℝ)^s := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    change (s:ℝ)*Real.log f < L+(s:ℝ)*Real.log d
    linarith only [hdiff,hL]
  exact_mod_cast hh

/-- Any two possible lengths at distance less than k, above 10^k, must be consecutive
and must have the same exponent. This does not require a digit-sum hypothesis. -/
theorem global_spacing {k d f s e : ℕ} (hk : 0 < k) (hk₀ : 10^k ≤ d)
    (hdf : d < f) (hwin : f < d+k) (hd : Width (d^s) d) (hf : Width (f^e) f) :
    f=d+1 ∧ e=s := by
  have h10 : 10 ≤ d := (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k from hk)).trans hk₀
  have hfp : 0 < f := by omega
  have hclose := close_power hk hk₀ hdf hwin hd
  have hlow : 10^d ≤ f^e := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show d+1 ≤ f from hdf)
    rw [pow_succ] at h
    have := hf.1
    omega
  have he : e=s := by
    rcases lt_trichotomy e s with h|h|h
    · have hpow := Nat.pow_le_pow_right hfp (show e+1 ≤ s from h)
      rw [pow_succ] at hpow
      have hten := Nat.mul_le_mul_left (f^e) (show 10 ≤ f by omega)
      have hsmall := hd.2
      omega
    · exact h
    · have hpow := Nat.pow_le_pow_right hfp (show s+1 ≤ e from h)
      rw [pow_succ] at hpow
      have hmul : d^s*10^k ≤ f^s*f :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hdf.le s) (hk₀.trans hdf.le)
      have hh : 10^(d+k) ≤ 10*f^e := calc
        (10:ℕ)^(d+k) = 10^d*10^k := pow_add _ _ _
        _ ≤ (10*d^s)*10^k := Nat.mul_le_mul_right _ hd.1
        _ ≤ 10*f^e := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 (hmul.trans hpow)
      have hu := Nat.pow_le_pow_right (by decide : 0 < 10) (show f+1 ≤ d+k from hwin)
      rw [pow_succ] at hu
      have hsmall := hf.2
      omega
  refine ⟨?_,he⟩
  rw [he] at hf
  by_contra! h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (show d+2 ≤ f by omega)
  rw [pow_succ, pow_succ (10:ℕ) d] at hpow
  have hsmall := hd.2
  have hbig := hf.1
  omega

/-- At most two possible digit lengths in *every* interval of k consecutive lengths
starting at a >= 10^k. This implies zero upper Banach density. -/
theorem global_interval_card {k a : ℕ} (hk : 0 < k) (ha : 10^k ≤ a) (F : Finset ℕ)
    (hF : ∀ d ∈ F, a ≤ d ∧ d < a+k ∧ ∃ s : ℕ, Width (d^s) d) : F.card ≤ 2 := by
  by_cases hn : F.Nonempty
  · let d := F.min' hn
    have hmem : d ∈ F := F.min'_mem hn
    obtain ⟨had,_,s,hs⟩ := hF d hmem
    have hsub : F ⊆ {d,d+1} := by
      intro f hf
      have hmin : d ≤ f := F.min'_le f hf
      rcases hmin.eq_or_lt with h|h
      · simp [h]
      · obtain ⟨_,hfw,e,he⟩ := hF f hf
        have hpair := global_spacing hk (ha.trans had) h (by omega) hs he
        simp [hpair.1]
    exact (Finset.card_le_card hsub).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end A113010Gap
