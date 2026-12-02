import QuotientSize

/-! The explicit fourth-power logarithmic estimate used in the quintic case. -/
namespace A113609.OrderFive
open Real

private theorem log_linear {u : ℝ} (hu : 10^7≤u) : 130000*log u<u := by
  let y := u/10^7
  have y1 : 1≤y := by dsimp [y]; linarith
  have yp : 0<y := by linarith
  have eq : u=(10:ℝ)^7*y := by dsimp [y]; ring
  have l := log_le_log (by norm_num : (0:ℝ)<10^7) (by norm_num : (10:ℝ)^7≤2^24)
  rw [log_pow 2 24] at l
  have ly := log_le_sub_one_of_pos yp
  have split : log u=log ((10:ℝ)^7)+log y := by
    conv_lhs => rw [eq,log_mul (by norm_num) yp.ne']
  norm_num at eq split l
  have l2 : log (2:ℝ)<1 := lt_trans log_two_lt_d9 (by norm_num)
  linarith only [eq,split,l,l2,ly,y1]

/-- This already holds from 10^28, below the previous quotient cutoff. -/
theorem fourth_power_box {t : ℕ} (ht : 10^28≤t) :
    66*(7563*log (t:ℝ))^4<t := by
  let v := sqrt (t:ℝ)
  let u := sqrt v
  have vs : v^2=t := Real.sq_sqrt (by positivity)
  have v0 : 0≤v := Real.sqrt_nonneg _
  have us : u^2=v := Real.sq_sqrt v0
  have u0 : 0≤u := Real.sqrt_nonneg _
  have vl : (10:ℝ)^14≤v := by
    have z : (10:ℝ)^28≤t := by exact_mod_cast ht
    nlinarith only [z,vs,v0,sq_nonneg (v-(10:ℝ)^14)]
  have ul : (10:ℝ)^7≤u := by
    nlinarith only [vl,us,u0,sq_nonneg (u-(10:ℝ)^7)]
  have u4 : u^4=t := by rw [show (4:ℕ)=2*2 by decide,pow_mul,us,vs]
  have lu : log (t:ℝ)=4*log u := by rw [←u4,log_pow]; norm_num
  have l0 : 0≤log u := log_nonneg (by linarith : 1≤u)
  have s : 4*(7563*log (t:ℝ))<u := by rw [lu]; linarith [log_linear ul]
  have non : 0≤4*(7563*log (t:ℝ)) := by positivity
  have pow4 := pow_lt_pow_left₀ s non (by decide : (4:ℕ)≠0)
  nlinarith only [pow4,u4,sq_nonneg ((7563*log (t:ℝ))^2)]

end A113609.OrderFive
