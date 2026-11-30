import DecimalBounds

/-! At most three candidate exponents at each integer ratio of length to exponent. -/
namespace A113010Gap

private theorem real_root_gap {x y : ℝ} {m : ℕ} (hm : 10 ≤ m) (hx : 0 < x) (hxy : x < y)
    (hpow : y^m ≤ 10*x^m) : (m:ℝ)*(y-x) < 3*x := by
  let z := y/x
  have hz : 1<z := (one_lt_div hx).mpr hxy
  have hz0 : 0<z := by linarith
  have hzpow : z^m ≤ 10 := by
    dsimp [z]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hx m)).mpr hpow
  have hzbound : z < 13/10 := by
    by_contra! h
    have ha : (13/10:ℝ)^10 ≤ z^10 := pow_le_pow_left₀ (by norm_num) h _
    have hb := pow_le_pow_right₀ hz.le hm
    have hc : (10:ℝ)<(13/10:ℝ)^10 := by norm_num
    linarith
  have hlog : (m:ℝ)*Real.log z ≤ L := by
    have h := Real.log_le_log (pow_pos hz0 m) hzpow
    simpa only [Real.log_pow,L] using h
  have htan : 1-1/z ≤ Real.log z := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz0)
    rw [Real.log_inv] at h
    rw [one_div]
    linarith
  have htan' : z-1 ≤ z*Real.log z := calc
    _ = z*(1-1/z) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htan hz0.le
  have hsum : (m:ℝ)*(z-1) ≤ z*L := calc
    _ ≤ (m:ℝ)*(z*Real.log z) := mul_le_mul_of_nonneg_left htan' (Nat.cast_nonneg _)
    _ = z*((m:ℝ)*Real.log z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hz0.le
  have hnum : z*L<3 := calc
    _ < (13/10:ℝ)*L := mul_lt_mul_of_pos_right hzbound (Real.log_pos (by norm_num))
    _ < _ := by unfold L; rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  calc
    _ = ((m:ℝ)*(z-1))*x := by dsimp [z]; field_simp
    _ < _ := mul_lt_mul_of_pos_right (hsum.trans_lt hnum) hx

/-- For s>=10 and d=b*s, width alone puts d within 3*b below the next decimal power. -/
theorem divisible_width {d s b : ℕ} (hs : 10 ≤ s) (hd : 0 < d) (he : d=b*s)
    (hw : Width (d^s) d) : d<10^b ∧ 10^b<d+3*b := by
  have heq : (10^b)^s = (10:ℕ)^d := by rw [← pow_mul,← he]
  have hl : d^s < (10^b)^s := hw.2.trans_eq heq.symm
  have hp : (10^b)^s ≤ 10*d^s := heq.trans_le hw.1
  have hxy : d < 10^b := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h s)) hl
  have hx : (s:ℝ)*((10:ℝ)^b-d)<3*d := real_root_gap hs (by exact_mod_cast hd)
    (by exact_mod_cast hxy) (by exact_mod_cast hp)
  have hn : s*(10^b-d)<3*d := by
    have hh : (s:ℝ)*((10^b-d:ℕ):ℝ) < 3*d := by
      rw [Nat.cast_sub hxy.le,Nat.cast_pow,Nat.cast_ofNat]
      exact hx
    exact_mod_cast hh
  have hh : (10^b-d)*s < (3*b)*s := calc
    _ = s*(10^b-d) := mul_comm _ _
    _ < 3*d := hn
    _ = (3*b)*s := by rw [he]; ring
  have hb := Nat.lt_of_mul_lt_mul_right hh
  exact ⟨hxy,by omega⟩

/-- At a prescribed positive integer quotient b=d/s, there are at most three
values of s to try, without restricting the primitive decimal core. -/
theorem divisible_three {d s b : ℕ} (hs : 10 ≤ s) (hd : 0 < d) (he : d=b*s)
    (hw : Width (d^s) d) : s ≤ (10^b-1)/b ∧ (10^b-1)/b ≤ s+2 := by
  have hb : 0<b := by
    by_contra! h
    have hz : b=0 := by omega
    simp [hz] at he
    omega
  obtain ⟨h1,h2⟩ := divisible_width hs hd he hw
  constructor
  · apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_comm s,← he]
    omega
  · suffices hh : (10^b-1)/b < s+3 by omega
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.add_mul,mul_comm s,← he]
    omega

end A113010Gap

