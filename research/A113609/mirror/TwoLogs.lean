import MirrorArithmetic

/-! Theorem 4 of Bennett–Bugeaud–Mignotte, applied to a gap of two. -/
namespace A113609.Mirror
open Real

/-- Published lower bound, specialized to distinct rational primes of height log p, log r. -/
def PaperTwoLogs : Prop := ∀ p r a b : ℕ, p.Prime → r.Prime → p≠r →
    100≤p → 100≤r → 0<a → 0<b →
    -(25.2:ℝ)*(max (log ((a:ℝ)/log r+(b:ℝ)/log p) + 0.38) 10)^2*log p*log r
      ≤ log |(b:ℝ)*log r-(a:ℝ)*log p|

private theorem normalized_bound {t : ℝ} (h : t <
    25.2*(max (log (2*t)+0.38) 10)^2+1) : t<2521 := by
  by_contra! ht
  let y := sqrt (t/2521)
  have hy2 : y^2=t/2521 := Real.sq_sqrt (by positivity)
  have hy0 : 0≤y := Real.sqrt_nonneg _
  have hy : 1≤y := by nlinarith only [hy0, hy2, ht, sq_nonneg (y-1)]
  have ypos : 0<y := by linarith
  have ly := log_le_sub_one_of_pos ypos
  have bound : log 5042+0.38 < 10 := by
    have le := log_le_log (by norm_num : (0:ℝ)<5042) (by norm_num : (5042:ℝ)≤2^13)
    rw [log_pow] at le
    norm_num at le
    linarith [log_two_lt_d9]
  have prod : 2*t=5042*y^2 := by linarith only [hy2]
  have lc : log (2*t)+0.38≤10*y := by
    rw [prod,log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith
  have m := max_le lc (show 10≤10*y by linarith)
  have m0 : 0≤ max (log (2*t)+0.38) 10 := le_trans (by norm_num : (0:ℝ)≤10) (le_max_right _ _)
  have sq := pow_le_pow_left₀ m0 m 2
  nlinarith only [sq,h,hy2,ht]

private theorem primes_ne {p r a b : ℕ} (large : 100≤p)
    (ha : 0<a) (hb : 0<b) (gap : p^a+2=r^b) : p≠r := by
  rintro rfl
  have dvd : p∣p^a+2 := gap ▸ dvd_pow_self p hb.ne'
  have h2 := (Nat.dvd_add_right (dvd_pow_self p ha.ne')).mp dvd
  have := Nat.le_of_dvd (by decide : 0<2) h2
  omega

/-- Uniform in both bases: the other prime's logarithm controls each exponent. -/
theorem exponent_bounds (paper : PaperTwoLogs) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lp : 100≤p) (lr : 100≤r) (ha : 0<a) (hb : 0<b) (gap : p^a+2=r^b) :
    (a:ℝ)<2521*log r ∧ (b:ℝ)<2521*log p := by
  let P := log (p:ℝ)
  let R := log (r:ℝ)
  have p4 : 4<P := log_base_lower lp
  have r4 : 4<R := log_base_lower lr
  have ppos : 0<P := by linarith
  have rpos : 0<R := by linarith
  let t := (b:ℝ)/P
  let F := (b:ℝ)*R-(a:ℝ)*P
  have gl := gap_logs hp.one_lt hr.pos gap
  have fpos : 0<F := gl.1
  have le : (a:ℝ)/R < t := (div_lt_div_iff₀ rpos ppos).mpr (by dsimp [F] at fpos; linarith)
  have sp : 0<(a:ℝ)/R+(b:ℝ)/P := by positivity
  have lsum := log_le_log sp (show (a:ℝ)/R+(b:ℝ)/P ≤ 2*t by change (a:ℝ)/R+t≤2*t; linarith)
  let m := max (log (2*t)+0.38) 10
  let m' := max (log ((a:ℝ)/R+(b:ℝ)/P)+0.38) 10
  have mm : m'≤ m := max_le_max_right _ (by linarith)
  have m0 : 0≤ m' := le_trans (by norm_num : (0:ℝ)≤10) (le_max_right _ _)
  have sq := pow_le_pow_left₀ m0 mm 2
  have paperBound := paper p r a b hp hr (primes_ne lp ha hb gap) lp lr ha hb
  change -25.2*m'^2*P*R ≤ log |F| at paperBound
  rw [abs_of_pos fpos] at paperBound
  have weakened : -25.2*m^2*P*R ≤ log F := le_trans
    (by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sq ppos.le) rpos.le])
    paperBound
  have x2 : (2:ℝ)≤(p:ℝ)^a := by exact_mod_cast
    (show 2≤p^a from le_trans hp.two_le (Nat.le_pow ha))
  have gp : (p:ℝ)^a+2=(r:ℝ)^b := by exact_mod_cast gap
  have up : F≤4/(r:ℝ)^b := le_trans gl.2 (by
    rw [div_le_div_iff₀ (by positivity) (by positivity),←gp]; linarith)
  have lfour : log (4:ℝ)<P*R := by
    have l4 : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    nlinarith [log_two_lt_d9, mul_nonneg (sub_nonneg.mpr p4.le) (sub_nonneg.mpr r4.le)]
  have upper := log_le_log fpos up
  rw [log_div (by norm_num) (by positivity),log_pow] at upper
  change log F ≤ log 4-(b:ℝ)*R at upper
  have tP : t*P=b := div_mul_cancel₀ _ ppos.ne'
  have ratioBound : t<25.2*m^2+1 := by
    apply (mul_lt_mul_iff_left₀ (mul_pos ppos rpos)).mp
    nlinarith only [weakened,upper,lfour,congrArg (fun z : ℝ => z*R) tP]
  have fin := normalized_bound ratioBound
  exact ⟨(div_lt_iff₀ rpos).mp (lt_trans le fin),
         (div_lt_iff₀ ppos).mp fin⟩

end A113609.Mirror
