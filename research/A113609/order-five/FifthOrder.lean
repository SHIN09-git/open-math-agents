import CubicLift
import QuinticSize
import CubicOrder

/-! Fifth order modulo p+1 in the large-quotient branch of A113609. -/
namespace A113609.OrderFive
open Mirror A113609.Quotient Real

private theorem exponent_lt {p r a b t : ℕ} (hr : 2<r) (ht : 3≤t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : a<b := by
  have h := Nat.mul_le_mul_left (r-1) ht
  have rp : r≤p := by omega
  by_contra! ba
  have z := (Nat.pow_le_pow_right (by omega : 0<r) ba).trans (Nat.pow_le_pow_left rp a)
  omega

/-- The fifth upper exponent already fails by the 3-adic valuation alone;
neither the exact order nor a class-number or logarithmic estimate is needed. -/
theorem no_b_five {p r a t : ℕ} (hp : p.Prime) (hr : r.Prime) (pl : 25<p) (rl : 2<r)
    (ha : 2≤a) (ht : 3≤t) (split : p+1=(r-1)*t) (three : 3∣r-1) : p^a+2≠r^5 := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr pl ha (by decide : 2≤5) gap
  have small := exponent_lt rl ht split gap
  have nd := (shared_valuation hp.pos hr.one_lt oa (by decide : 0<5) (by omega)
    split Nat.prime_three (by decide) three gap).1
  obtain ⟨i,hi⟩ := oa
  exact nd (show 3∣a by rw [show a=3 by omega])

/-- The quotient n in kC=a+mn is small because r^5=1+mC and m=gt. -/
private theorem carry_bound {r g m t a b k C n : ℕ} (small : r≤2*g) (cover : g≤b*t)
    (split : m=g*t) (mp : 0 < m) (kb : k≤b) (lift : r^5=1+m*C) (first : k*C=a+m*n) :
    n≤32*b^3*g := by
  apply Nat.le_of_mul_le_mul_right (c:=m^2) _ (pow_pos mp 2)
  calc n*m^2 = (m*n)*m := by ring
       _ ≤ (k*C)*m := Nat.mul_le_mul_right _ (by omega)
       _ = k*(m*C) := by ring
       _ ≤ b*(2*g)^5 := Nat.mul_le_mul kb (le_trans (by omega : m*C≤r^5) (Nat.pow_le_pow_left small 5))
       _ = (32*b*g^3)*g^2 := by ring
       _ ≤ (32*b*g^3)*(b*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cover 2)
       _ = (32*b^3*g)*m^2 := by rw [split]; ring

private theorem obstruction_bound {a b k n g : ℕ} (ab : a≤b) (kb : k≤b)
    (bp : 0<b) (gp : 0<g) (bound : n≤32*b^3*g) :
    2*k*n+(k-1)*a^2+k*a*(a-1) ≤ 66*b^4*g := by
  have x : 2*k*n≤64*b^4*g := calc
    2*k*n ≤ 2*b*(32*b^3*g) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 kb) bound
    _ = _ := by ring
  have y : (k-1)*a^2≤b^3 := calc
    (k-1)*a^2 ≤ b*b^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ab 2)
    _ = _ := by ring
  have z : k*a*(a-1)≤b^3 := calc
    k*a*(a-1) ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul kb ab) (by omega)
    _ = _ := by ring
  have extra : b^3≤b^4*g := calc
    b^3 ≤ b^3*(b*g) := Nat.le_mul_of_pos_right _ (Nat.mul_pos bp gp)
    _ = _ := by ring
  nlinarith only [x,y,z,extra]

/-- Before any analytic input, the fifth-period condition forces t≤66 b⁴. -/
theorem quintic_quotient_bound {p r a b k t : ℕ} (pl : 100≤p) (rl : 100≤r)
    (ha : 2≤a) (oa : Odd a) (hk : 0<k) (bk : b=5*k) (ht : 3≤t)
    (split : p+1=(r-1)*t) (period : (r:ZMod (p+1))^5=1) (gap : p^a+2=r^b) :
    t≤66*b^4 := by
  by_contra! large
  let m := p+1
  let g := r-1
  have mp : 0 < m := by dsimp [m]; omega
  have gp : 0<g := by dsimp [g]; omega
  have tp : 0<t := by omega
  have factor : m=g*t := split
  have ab := exponent_lt (by omega : 2<r) ht split gap
  have bp : 0<b := by omega
  have kb : k≤b := by omega
  have tm : t ≤ m := factor ▸ Nat.le_mul_of_pos_left _ gp
  have gm : g ≤ m := factor ▸ Nat.le_mul_of_pos_right _ tp
  have b4 : b≤b^4 := Nat.le_self_pow (by decide) _
  have alt : a < m := by omega
  have cover : g≤b*t := by
    have dp : g∣p+1 := split ▸ dvd_mul_right _ _
    have e := adaptive_gap pl rl ha oa dp (dvd_rfl : g∣r-1) gap
    have z : g^2≤b*m := e.trans (max_le (Nat.mul_le_mul_right m ab.le) (Nat.mul_le_mul_left b gm))
    apply Nat.le_of_mul_le_mul_left (c:=g) _ gp
    calc g*g = g^2 := by ring
         _ ≤ b*m := z
         _ = g*(b*t) := by rw [factor]; ring
  have cong : r^5 ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by push_cast; exact period)
  have r5 : 1≤r^5 := Nat.one_le_pow 5 r (by omega)
  obtain ⟨C,hC⟩ := (Nat.modEq_iff_dvd' r5).mp cong.symm
  have lift : r^5=1+m*C := by omega
  have firstMod := square_lift (by omega : 0<r) oa (show r^5=1+(p+1)*C from lift)
    (by rwa [←bk] : p^a+2=r^(5*k))
  change a%m=(k*C)%m at firstMod
  rw [Nat.mod_eq_of_lt alt] at firstMod
  let n := (k*C)/m
  have first : k*C=a+m*n := by rw [firstMod]; exact (Nat.mod_add_div _ _).symm
  have block : p^a+2=(1+(p+1)*C)^k := by
    rw [←(show r^5=1+(p+1)*C from lift),←pow_mul,←bk]
    exact gap
  have div := second_lift oa hk (show k*C=a+(p+1)*n from first) (by rw [block])
  have pos : 0<2*k*n+(k-1)*a^2+k*a*(a-1) := by
    have v := Nat.mul_pos (Nat.mul_pos hk oa.pos) (show 0<a-1 by omega)
    omega
  have nb := carry_bound (show r≤2*g by dsimp [g]; omega) cover factor mp kb lift first
  have ob := obstruction_bound ab.le kb bp gp nb
  have strict : 66*b^4*g < m := by rw [factor,mul_comm g t]; exact Nat.mul_lt_mul_of_pos_right large gp
  exact (not_lt_of_ge (Nat.le_of_dvd pos div)) (ob.trans_lt strict)

/-- The class-number sieve for the surviving square-lift candidate.
The lower cutoff on k is independent of the two-logarithm estimate. -/
theorem class_candidate {p r a k t H : ℕ} (pl : 100≤p) (rl : 100≤r) (ha : 2≤a)
    (oa : Odd a) (hk : 0<k) (ht : 25*10^36<t) (split : p+1=(r-1)*t)
    (period : (r:ZMod (p+1))^5=1) (cls : 10*k∣H) (gap : p^a+2=r^(5*k)) :
    k∣H/10 ∧ 156902194≤k := by
  obtain ⟨j,hj⟩ := cls
  refine ⟨⟨j,?_⟩,?_⟩
  · rw [hj,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<10)]
  · have bound := quintic_quotient_bound pl rl ha oa hk rfl (by omega) split period gap
    by_contra! small
    have v := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (show k≤156902193 by omega)) 4
    have w := Nat.mul_le_mul_left 66 v
    have num : 66*(5*156902193)^4≤25*10^36 := by decide +kernel
    omega

/-- Complete fifth-order exclusion; b can have either parity. -/
theorem no_order_five (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ht : 10^28≤t)
    (split : p+1=(r-1)*t) (ord : orderOf (r:ZMod (p+1))=5) : p^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have db := orderOf_dvd_of_pow_eq_one (lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap)
  rw [ord] at db
  obtain ⟨k,bk⟩ := db
  have period : (r:ZMod (p+1))^5=1 := ord ▸ pow_orderOf_eq_one _
  have bound := quintic_quotient_bound pl rl ha oa (by omega) bk (by omega) split period gap
  have bb := (quotient_bounds paper hp hr pl rl ha hb (by omega) split gap).2.2.2
  have pow4 := pow_lt_pow_left₀ bb (Nat.cast_nonneg b) (by decide : (4:ℕ)≠0)
  have cap := fourth_power_box ht
  have nec : (t:ℝ)≤66*(b:ℝ)^4 := by exact_mod_cast bound
  linarith only [pow4,cap,nec]

theorem seven_le_order (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (ht : 10^28≤t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : 7≤orderOf (r:ZMod (p+1)) := by
  have five := five_le_order paper hp hr pl rl ha hb ob (by omega) split gap
  have ne : orderOf (r:ZMod (p+1))≠5 := fun h => no_order_five paper hp hr pl rl ha hb ht split h gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have odd : Odd (orderOf (r:ZMod (p+1))) :=
    ob.of_dvd_nat (orderOf_dvd_of_pow_eq_one (lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap))
  obtain ⟨i,hi⟩ := odd
  omega

/-- In the two original residue classes the earlier quotient theorem supplies
the size threshold automatically. -/
theorem mirror_fifth_exclusion (paper : PaperTwoLogs) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lp : p ≡ K-1 [MOD K]) (ur : r ≡ 1 [MOD K]) (ha : 2≤a) (hb : 2≤b)
    (div : r-1∣p+1) (ord : orderOf (r:ZMod (p+1))=5) : p^a+2≠r^b := by
  intro gap
  obtain ⟨_,_,pl,rl⟩ := class_facts hr lp ur
  have pos : 0<r-1 := by omega
  have gd := Nat.gcd_eq_right div
  obtain ⟨t,split⟩ := div
  have size := reduced_cofactors_gt paper hp hr lp ur ha hb gap
  dsimp only at size
  rw [gd,split,Nat.mul_div_cancel_left _ pos,Nat.div_self pos] at size
  exact no_order_five paper hp hr pl rl ha hb (by omega) split ord gap

end A113609.OrderFive
