import MirrorRange
import TwoLogs

/-! Consequences of the two-logarithm estimate for the entire mirror class. -/
namespace A113609.Mirror
open Real

theorem gcd_size_bound (paper : PaperTwoLogs) {p r a b g : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (oa : Odd a)
    (dp : g∣p+1) (dr : g∣r-1) (gap : p^a+2=r^b) :
    (g:ℝ)^2 < 2521 * max (((p:ℝ)+1)*log r) (((r:ℝ)-1)*log p) := by
  have he := exponent_bounds paper hp hr pl rl (by omega) (by omega) gap
  have h := adaptive_gap pl rl ha oa dp dr gap
  rcases le_max_iff.mp h with hl | hu
  · have hc : (g:ℝ)^2 ≤ (a:ℝ)*((p:ℝ)+1) := by exact_mod_cast hl
    have hs := mul_lt_mul_of_pos_right he.1 (by positivity : (0:ℝ)<p+1)
    have hm := le_max_left (((p:ℝ)+1)*log r) (((r:ℝ)-1)*log p)
    nlinarith only [hc,hs,hm]
  · have hc := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast [Nat.cast_sub (by omega : 1≤r)] at hc
    have rr : (1:ℝ)<r := by exact_mod_cast hr.one_lt
    have hs := mul_lt_mul_of_pos_right he.2 (sub_pos.mpr rr)
    have hm := le_max_right (((p:ℝ)+1)*log r) (((r:ℝ)-1)*log p)
    nlinarith only [hc,hs,hm]

private def cutoff : ℕ := 3*10^80

set_option exponentiation.threshold 512 in
private theorem log_cutoff {n : ℕ} (hn : 0<n) (h : n≤cutoff) : log (n:ℝ)<186 := by
  have le : (n:ℝ)≤2^268 := by exact_mod_cast (h.trans (by decide : cutoff≤2^268))
  have lg := log_le_log (by positivity) le
  rw [log_pow] at lg
  norm_num at lg
  linarith [log_two_lt_d9]

/-- A rectangle of prime bases, with both exponents unrestricted. -/
theorem bases_gt (paper : PaperTwoLogs) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lp : p ≡ K-1 [MOD K]) (ur : r ≡ 1 [MOD K]) (ha : 2≤a) (hb : 2≤b)
    (gap : p^a+2=r^b) : 3*10^80 < max p r := by
  obtain ⟨dp,dr,pl,rl⟩ := class_facts hr lp ur
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have en := exponent_bounds paper hp hr pl rl (by omega) (by omega) gap
  by_contra! hn
  have zp : p≤cutoff := (le_max_left p r).trans hn
  have zr : r≤cutoff := (le_max_right p r).trans hn
  have ha' : a≤468906 := by
    have h : (a:ℝ)<468906 := by linarith [en.1,log_cutoff hr.pos zr]
    exact_mod_cast h.le
  have hb' : b≤468906 := by
    have h : (b:ℝ)<468906 := by linarith [en.2,log_cutoff hp.pos zp]
    exact_mod_cast h.le
  have h := adaptive_gap pl rl ha oa dp dr gap
  have cap : max (a*(p+1)) (b*(r-1)) ≤ 468906*(cutoff+1) := max_le
    (Nat.mul_le_mul ha' (by omega)) (Nat.mul_le_mul hb' (by omega))
  exact (by decide +kernel : ¬K^2≤468906*(cutoff+1)) (h.trans cap)


/-- Jointly reducing p+1 and r−1 leaves at least one large cofactor even when
the bases have no upper bound. -/
theorem reduced_cofactors_gt (paper : PaperTwoLogs) {p r a b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (lp : p ≡ K-1 [MOD K]) (ur : r ≡ 1 [MOD K])
    (ha : 2≤a) (hb : 2≤b) (gap : p^a+2=r^b) :
    let g := (p+1).gcd (r-1)
    25*10^36 < max ((p+1)/g) ((r-1)/g) := by
  let g := (p+1).gcd (r-1)
  let T : ℕ := 25*10^36
  change T < max ((p+1)/g) ((r-1)/g)
  obtain ⟨dp,dr,pl,rl⟩ := class_facts hr lp ur
  have gdP : g∣p+1 := Nat.gcd_dvd_left _ _
  have gdR : g∣r-1 := Nat.gcd_dvd_right _ _
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have base : K≤g := Nat.le_of_dvd gp (Nat.dvd_gcd dp dr)
  by_contra! h
  have pu : p+1≤g*T := by
    calc p+1 = g*((p+1)/g) := (Nat.mul_div_cancel' gdP).symm
         _ ≤ _ := Nat.mul_le_mul_left _ ((le_max_left _ _).trans h)
  have ru : r-1≤g*T := by
    calc r-1 = g*((r-1)/g) := (Nat.mul_div_cancel' gdR).symm
         _ ≤ _ := Nat.mul_le_mul_left _ ((le_max_right _ _).trans h)
  have kpos : (0:ℝ)<K := by exact_mod_cast (by decide : 0<K)
  have gpos : (0:ℝ)<g := by exact_mod_cast gp
  let y := (g:ℝ)/K
  have hy : 1≤y := (one_le_div kpos).mpr (by exact_mod_cast base)
  have eqg : y*K=g := div_mul_cancel₀ _ kpos.ne'
  have lT : log ((K:ℝ)*(T+1))<186 := by
    have l := log_cutoff (n:=K*(T+1)) (by decide) (by decide)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using l
  have lbound (n:ℕ) (npos : 0<n) (nn : n≤g*(T+1)) : log (n:ℝ) < 186*y := by
    have nc : (n:ℝ)≤y*((K:ℝ)*(T+1)) := by
      rw [← mul_assoc,eqg]; exact_mod_cast nn
    have v := log_le_log (by positivity) nc
    have yne : y≠0 := ne_of_gt (by linarith)
    have t1 : 0<(T:ℝ)+1 := by exact_mod_cast (show 0<T+1 by omega)
    rw [log_mul yne (mul_pos kpos t1).ne'] at v
    have ly := log_le_sub_one_of_pos (show 0<y by linarith)
    linarith
  have pcap : p≤g*(T+1) := by rw [Nat.mul_add_one]; omega
  have rcap : r≤g*(T+1) := by rw [Nat.mul_add_one]; omega
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have size := gcd_size_bound paper hp hr pl rl ha hb oa gdP gdR gap
  have gT : 0<(g:ℝ)*T := mul_pos gpos (by exact_mod_cast (by decide : 0<T))
  have puc : (p:ℝ)+1≤(g:ℝ)*T := by exact_mod_cast pu
  have ruc := (Nat.cast_le (α:=ℝ)).mpr ru
  push_cast [Nat.cast_sub (by omega : 1≤r)] at ruc
  have mx : max (((p:ℝ)+1)*log r) (((r:ℝ)-1)*log p) ≤ ((g:ℝ)*T)*(186*y) := by
    apply max_le
    · exact mul_le_mul puc (lbound r hr.pos rcap).le (log_natCast_nonneg r) gT.le
    · exact mul_le_mul ruc (lbound p hp.pos pcap).le (log_natCast_nonneg p) gT.le
  have small : (2521:ℝ)*T*186<K := by exact_mod_cast (by decide : 2521*T*186<K)
  have gy : 0<(g:ℝ)*y := mul_pos gpos (by linarith)
  have contra := mul_lt_mul_of_pos_right small gy
  have geq : (g:ℝ)^2=K*((g:ℝ)*y) := by rw [show (K:ℝ)*(g*y)=(y*K)*g by ring,eqg]; ring
  nlinarith only [size,mx,contra,geq]

end A113609.Mirror
