import QuotientSize

/-! The sixth-power estimate at the large-quotient threshold. -/
namespace A113609.OrderSeven
open Real

/-- Uniform numerical bound for the sixth power of the previous exponent estimate. -/
theorem sixth_power_box {t : ℕ} (ht : 10^37≤t) :
    128*(7563*log (t:ℝ))^6<t := by
  let T : ℝ := 10^37
  have Tpos : 0<T := by dsimp [T]; norm_num
  have ge : T≤(t:ℝ) := by dsimp [T]; exact_mod_cast ht
  have tp := Tpos.trans_le ge
  have initial : log T<86 := by
    have l := log_le_log Tpos (show T≤(2:ℝ)^123 by dsimp [T]; norm_num)
    rw [log_pow 2 123] at l
    simp only [Nat.cast_ofNat] at l
    linarith only [l,log_two_lt_d9]
  let y := (log (t:ℝ)-log T)/6
  have yn : 0≤y := div_nonneg (sub_nonneg.mpr (log_le_log Tpos ge)) (by norm_num)
  have expand : 6*y+log T=log (t:ℝ) := by dsimp [y]; ring
  have recover : T*(exp y)^6=(t:ℝ) := by
    calc T*(exp y)^6 = exp (log T+6*y) := by
           rw [exp_add,exp_log Tpos,show (6:ℝ)=(6:ℕ) by norm_num,exp_nat_mul]
         _ = t := by rw [add_comm,expand,exp_log tp]
  have upper : log (t:ℝ)<86*exp y := by linarith [add_one_le_exp y]
  have non : 0≤log (t:ℝ) := log_natCast_nonneg t
  have pow := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left upper (by norm_num : (0:ℝ)<7563))
    (mul_nonneg (by norm_num) non) (by decide : (6:ℕ)≠0)
  have base : (128:ℝ)*(7563*86)^6<T := by dsimp [T]; norm_num
  have h := mul_lt_mul_of_pos_right base (pow_pos (exp_pos y) 6)
  calc 128*(7563*log (t:ℝ))^6 < 128*(7563*(86*exp y))^6 :=
         mul_lt_mul_of_pos_left pow (by norm_num)
       _ = (128*(7563*86)^6)*(exp y)^6 := by ring
       _ < T*(exp y)^6 := h
       _ = t := recover

end A113609.OrderSeven
