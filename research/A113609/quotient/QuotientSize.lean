import MirrorOrders

/-! Logarithmic exponent bounds in terms of the quotient alone. -/
namespace A113609.Quotient
open Real Mirror

private theorem small_log {x : ℝ} (hx : 10^8≤x) : 16000*log x+4<x := by
  let y := x/10^8
  have yge : 1≤y := by dsimp [y]; linarith
  have yn : 0<y := by linarith
  have e : x=(10:ℝ)^8*y := by dsimp [y]; ring
  have z := log_le_log (by norm_num : (0:ℝ)<10^8) (by norm_num : (10:ℝ)^8≤2^27)
  rw [log_pow 2 27] at z
  norm_num at z
  have ly := log_le_sub_one_of_pos yn
  have v : log x=log ((10:ℝ)^8)+log y := by
    conv_lhs => rw [e,log_mul (by norm_num) yn.ne']
  norm_num at e v
  have l2 : log (2:ℝ)<1 := lt_trans log_two_lt_d9 (by norm_num)
  linarith only [e,v,yge,ly,z,l2]

theorem quotient_bounds (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime)
    (hr : r.Prime) (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b)
    (ht : 10^8≤t) (split : p+1=(r-1)*t) (gap : p^a+2=r^b) :
    r<t^2 ∧ p<t^3 ∧ (a:ℝ)<7563*log t ∧ (b:ℝ)<7563*log t := by
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have gd : r-1∣p+1 := split ▸ dvd_mul_right _ _
  have bound := gcd_size_bound paper hp hr pl rl ha hb oa gd dvd_rfl gap
  have bounds := exponent_bounds paper hp hr pl rl (by omega) (by omega) gap
  have r1 : 1≤r := by omega
  have rt : (p:ℝ)+1=((r:ℝ)-1)*t := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub r1] using
      (Nat.cast_inj (R:=ℝ)).mpr split
  have rbig : (1:ℝ)<r := by exact_mod_cast hr.one_lt
  have tlarge : (10:ℝ)^8≤t := by exact_mod_cast ht
  have ppos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have Bern := one_add_mul_le_pow (a:=(r:ℝ)-1) (by linarith : (-2:ℝ)≤(r:ℝ)-1) t
  rw [show 1+((r:ℝ)-1)=r by ring] at Bern
  have pbound : (p:ℝ)≤(r:ℝ)^t := by linarith [mul_comm (t:ℝ) ((r:ℝ)-1)]
  have lp := log_le_log ppos pbound
  rw [log_pow] at lp
  have side := mul_le_mul_of_nonneg_left lp (by linarith : (0:ℝ)≤r-1)
  have mx : ((r:ℝ)-1)*log p ≤ ((p:ℝ)+1)*log r := by
    rw [rt]; linarith only [side,mul_assoc ((r:ℝ)-1) t (log r)]
  rw [max_eq_left mx,Nat.cast_sub r1,Nat.cast_one,rt] at bound
  have slope : (r:ℝ)-1<2521*t*log r := by
    apply lt_of_mul_lt_mul_left (a:=(r:ℝ)-1) _ (by linarith : (0:ℝ)≤r-1)
    nlinarith only [bound]
  have rs : r<t^2 := by
    by_contra! big
    let u := sqrt (r:ℝ)
    have us : u^2=r := Real.sq_sqrt (by positivity)
    have up : 0≤u := Real.sqrt_nonneg _
    have tu : (t:ℝ)≤u := by
      have v : (t:ℝ)^2≤r := by exact_mod_cast big
      nlinarith [show (0:ℝ)≤t by positivity,sq_nonneg (u-(t:ℝ))]
    have su := small_log (tlarge.trans tu)
    have lu : log (r:ℝ)=2*log u := by rw [←us,log_pow]; norm_num
    have lu0 : 0≤log u := log_nonneg (by linarith)
    have small : 2521*log r<u/2 := by rw [lu]; linarith
    have v := mul_lt_mul_of_pos_left small (show (0:ℝ)<t by linarith)
    have v' := mul_le_mul_of_nonneg_right tu (show 0≤u/2 by positivity)
    nlinarith only [slope,us,v,v',rbig, show (100:ℝ)≤r by exact_mod_cast rl]
  have ps : p<t^3 := by
    have h := Nat.mul_le_mul_right t (show r-1≤t^2 by omega)
    rw [show t^2*t=t^3 by ring] at h
    omega
  have lt0 : 0≤log (t:ℝ) := log_nonneg (by linarith)
  have logp := log_le_log ppos ((Nat.cast_le (α:=ℝ)).mpr ps.le)
  have logr := log_le_log (by positivity : (0:ℝ)<r) ((Nat.cast_le (α:=ℝ)).mpr rs.le)
  simp only [Nat.cast_pow,log_pow] at logp logr
  norm_num at logp logr
  exact ⟨rs,ps,by linarith [bounds.1],by linarith [bounds.2]⟩

/-- The logarithmic threshold used for safe prime quotients is below the
quotient once t is at least 10^8. -/
theorem threshold_lt {t : ℕ} (ht : 10^8≤t) : 15126*log (t:ℝ)+1<t := by
  have lt := small_log (by exact_mod_cast ht : (10:ℝ)^8≤t)
  linarith [log_natCast_nonneg t]

/-- Two bounded exponents have product smaller than t (and hence p+1). -/
theorem exponent_box {t : ℕ} (ht : 10^16≤t) : (7563*log (t:ℝ))^2<t := by
  let u := sqrt (t:ℝ)
  have us : u^2=t := Real.sq_sqrt (by positivity)
  have u0 : 0≤u := Real.sqrt_nonneg _
  have big : (10:ℝ)^8≤u := by
    have v : (10:ℝ)^16≤t := by exact_mod_cast ht
    nlinarith only [v,us,u0,sq_nonneg (u-(10:ℝ)^8)]
  have logt : log (t:ℝ)=2*log u := by rw [←us,log_pow]; norm_num
  have small := small_log big
  have b : 7563*log (t:ℝ)<u := by rw [logt]; linarith [log_nonneg (by linarith : 1≤u)]
  have z := mul_self_lt_mul_self (by positivity : 0≤7563*log (t:ℝ)) b
  nlinarith only [us,z]

end A113609.Quotient
