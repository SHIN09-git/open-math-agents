import UpperSide
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Arithmetic of the simultaneous congruences p = −1 and r = 1. -/
namespace A113609.Mirror
open Real

private lemma expand_linear (x : ℤ) (n : ℕ) :
    ∃ c : ℤ, (1+x)^n = 1 + (n:ℤ)*x + x^2*c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨n+c+c*x, by rw [pow_succ,hc]; push_cast; ring⟩

/-- One more level of the common modulus remembers both exponents. -/
theorem square_divides {p r a b g : ℕ} (oa : Odd a) (hr : 1≤r)
    (dp : g∣p+1) (dr : g∣r-1) (gap : p^a+2=r^b) :
    (g:ℤ)^2 ∣ (a:ℤ)*(p+1)-(b:ℤ)*(r-1) := by
  obtain ⟨c,hc⟩ := expand_linear (-(p+1):ℤ) a
  obtain ⟨d,hd⟩ := expand_linear ((r:ℤ)-1) b
  rw [show 1+(-((p:ℤ)+1)) = -(p:ℤ) by ring, oa.neg_pow] at hc
  rw [show 1+((r:ℤ)-1) = (r:ℤ) by ring] at hd
  have hg : (p:ℤ)^a+2=(r:ℤ)^b := by exact_mod_cast gap
  obtain ⟨u,hu⟩ := dp
  obtain ⟨v,hv⟩ := dr
  have pu : (p:ℤ)+1=(g:ℤ)*u := by exact_mod_cast hu
  have rv : (r:ℤ)-1=(g:ℤ)*v := by
    rw [← Nat.cast_one (R:=ℤ), ← Nat.cast_sub hr]; exact_mod_cast hv
  refine ⟨(u:ℤ)^2*c+(v:ℤ)^2*d, ?_⟩
  calc (a:ℤ)*(p+1)-(b:ℤ)*(r-1) = ((p:ℤ)+1)^2*c+((r:ℤ)-1)^2*d := by
         linear_combination hc + hd + hg
       _ = _ := by rw [pu,rv]; ring

theorem gap_logs {p r a b : ℕ} (hp : 1<p) (hr : 0<r)
    (gap : p^a+2=r^b) :
    0 < (b:ℝ)*log r-(a:ℝ)*log p ∧
    (b:ℝ)*log r-(a:ℝ)*log p ≤ 2/(p:ℝ)^a := by
  have x0 : (0:ℝ)<(p:ℝ)^a := by positivity
  have gp : (p:ℝ)^a+2=(r:ℝ)^b := by exact_mod_cast gap
  have ratio : (r:ℝ)^b/(p:ℝ)^a=1+2/(p:ℝ)^a := by rw [←gp]; field_simp
  have form : (b:ℝ)*log r-(a:ℝ)*log p=log (1+2/(p:ℝ)^a) := by
    rw [←ratio,log_div (by positivity) x0.ne',log_pow,log_pow]
  rw [form]
  have pos : 0<(2:ℝ)/(p:ℝ)^a := by positivity
  exact ⟨log_pos (by linarith), by linarith [log_le_sub_one_of_pos (by positivity : 0<1+2/(p:ℝ)^a)]⟩

theorem log_base_lower {n : ℕ} (h : 100≤n) : 4 < log (n:ℝ) := by
  have h64 : (2:ℝ)^6≤n := by exact_mod_cast (show 2^6≤n by omega)
  have v := log_le_log (by positivity) h64
  rw [log_pow] at v
  norm_num at v
  linarith [log_two_gt_d9]

private theorem log_slope (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    x*(log y-log x) ≤ y-x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_right h hx.le
  field_simp at this
  linarith

/-- The first-order congruence cannot hold as an equality of ordinary integers. -/
theorem unequal_products {p r a b : ℕ} (hp : 100≤p) (hr : 100≤r) (ha : 2≤a)
    (gap : p^a+2=r^b) : a*(p+1) ≠ b*(r-1) := by
  intro same
  have cop := GeneralGap.exponents_coprime (by omega : 0<p) (by omega : 0<a) gap
  have bd : b∣p+1 := cop.symm.dvd_of_dvd_mul_left (same ▸ dvd_mul_right b (r-1))
  have small : b≤p+1 := Nat.le_of_dvd (by omega) bd
  have haba : a≠b := by
    rintro rfl
    exact GeneralGap.no_equal_exponent (by omega : 0<p) ha gap
  have posp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have posr : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have sreal : (a:ℝ)*(p+1)=(b:ℝ)*(r-1) := by
    have s := congrArg (fun x : ℕ => (x:ℝ)) same
    push_cast [Nat.cast_sub (by omega : 1≤r)] at s
    exact s
  have gl := gap_logs (by omega : 1<p) (by omega : 0<r) gap
  have px : (2:ℝ)≤(p:ℝ)^a := by exact_mod_cast
    (show 2≤p^a from le_trans (by omega : 2≤p) (Nat.le_pow (by omega)))
  have short : (b:ℝ)*log r-(a:ℝ)*log p ≤ 1 := gl.2.trans ((div_le_one (by positivity)).mpr px)
  rcases lt_or_gt_of_ne haba with hab | hba
  · have step : (a:ℝ)+1≤b := by exact_mod_cast hab
    have scaled := mul_le_mul_of_nonneg_left
      (log_slope (r:ℝ) p posr posp) (show (0:ℝ)≤a by positivity)
    have lr := mul_le_mul_of_nonneg_left (log_base_lower hr).le
      (show 0≤(b:ℝ)-a by linarith)
    have short' := mul_le_mul_of_nonneg_left short posr.le
    nlinarith only [scaled, short', sreal, mul_le_mul_of_nonneg_left lr posr.le,
      mul_le_mul_of_nonneg_right step posr.le, step, posr, show 0≤(a:ℝ) by positivity]
  · have step : (b:ℝ)+1≤a := by exact_mod_cast hba
    have lp := mul_le_mul_of_nonneg_left (log_base_lower hp).le
      (show 0≤(a:ℝ)-b by linarith)
    have scaled := mul_le_mul_of_nonneg_left
      (log_slope (p:ℝ) r posp posr) (show (0:ℝ)≤b by positivity)
    have sp : (b:ℝ)≤p+1 := by exact_mod_cast small
    have p100 : (100:ℝ)≤p := by exact_mod_cast hp
    have positive := mul_pos gl.1 posp
    have enough := mul_nonneg (show 0≤(a:ℝ)-b-1 by linarith) (show 0≤3*(p:ℝ)-1 by linarith)
    nlinarith only [sreal, scaled, mul_le_mul_of_nonneg_left lp posp.le, positive, enough, sp, p100]

/-- A lower bound in terms of any common divisor, valid at arbitrary height. -/
theorem adaptive_gap {p r a b g : ℕ} (hp : 100≤p) (hr : 100≤r) (ha : 2≤a)
    (oa : Odd a) (dp : g∣p+1) (dr : g∣r-1) (gap : p^a+2=r^b) :
    g^2 ≤ max (a*(p+1)) (b*(r-1)) := by
  have dv := square_divides oa (by omega : 1≤r) dp dr gap
  have ne := unequal_products hp hr ha gap
  have castSub : ((r-1:ℕ):ℤ)=(r:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1≤r)]; simp
  have d : ((g^2:ℕ):ℤ) ∣ ((a*(p+1):ℕ):ℤ)-((b*(r-1):ℕ):ℤ) := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,castSub] using dv
  rcases lt_or_gt_of_ne ne with h | h
  · rw [max_eq_right h.le]
    have h' : ((a*(p+1):ℕ):ℤ)<((b*(r-1):ℕ):ℤ) := by exact_mod_cast h
    have rev : ((g^2:ℕ):ℤ) ∣ ((b*(r-1):ℕ):ℤ)-((a*(p+1):ℕ):ℤ) := by
      simpa only [neg_sub] using (dvd_neg.mpr d)
    have := Int.le_of_dvd (sub_pos.mpr h') rev
    omega
  · rw [max_eq_left h.le]
    have h' : ((b*(r-1):ℕ):ℤ)<((a*(p+1):ℕ):ℤ) := by exact_mod_cast h
    have := Int.le_of_dvd (sub_pos.mpr h') d
    omega

end A113609.Mirror
