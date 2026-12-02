import SepticDivisibility
import SepticBounds
import SepticLog
import FifthOrder

/-! The complete order-seven exclusion for the large-quotient branch of A113609. -/
namespace A113609.OrderSeven
open Mirror A113609.Quotient Real

private theorem exponent_lt {p r a b t : ℕ} (hr : 2<r) (ht : 3≤t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : a<b := by
  have h := Nat.mul_le_mul_left (r-1) ht
  have rp : r≤p := by omega
  by_contra! ba
  have z := (Nat.pow_le_pow_right (by omega : 0<r) ba).trans (Nat.pow_le_pow_left rp a)
  omega

private theorem three_not_dvd {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 3<p) (rl : 3<r) (oa : Odd a) (ob : Odd b) (ht : 0<t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : ¬3∣a := by
  have lo := GeneralGap.lower_mod_three hp hr (by omega) (by omega) gap
  have hi := GeneralGap.odd_upper_mod_three lo oa ob gap
  exact (shared_valuation hp.pos hr.one_lt oa ob.pos ht split Nat.prime_three
    (by decide) (by omega : 3∣r-1) gap).1

/-- The original residue class has 5 dividing r-1. For b=7 the local valuations
then exclude both possible lower exponents, even for small t. -/
theorem no_b_seven {p r a t : ℕ} (hp : p.Prime) (hr : r.Prime) (pl : 25<p) (rl : 3<r)
    (ha : 2≤a) (ht : 3≤t) (split : p+1=(r-1)*t) (five : 5∣r-1) : p^a+2≠r^7 := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr pl ha (by decide : 2≤7) gap
  have ab := exponent_lt (by omega : 2<r) ht split gap
  have n3 := three_not_dvd hp hr (by omega) rl oa (by decide : Odd 7) (by omega) split gap
  have n5 := (shared_valuation hp.pos hr.one_lt oa (by decide : 0<7) (by omega) split
    (by decide : Nat.Prime 5) (by decide) five gap).1
  obtain ⟨i,hi⟩ := oa
  obtain h | h : a=3 ∨ a=5 := by omega
  · exact n3 (h ▸ dvd_rfl)
  · exact n5 (h ▸ dvd_rfl)

/-- Integer arithmetic alone bounds the quotient in the presence of a seventh period. -/
theorem septic_quotient_bound {p r a b k t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hk : 0<k) (bk : b=7*k) (ht : 3≤t)
    (split : p+1=(r-1)*t) (period : (r:ZMod (p+1))^7=1) (gap : p^a+2=r^b) :
    t≤128*b^6 := by
  by_contra! large
  let m := p+1
  let g := r-1
  have mp : 0 < m := by dsimp [m]; omega
  have gp : 0<g := by dsimp [g]; omega
  have factor : m=g*t := split
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha (by omega : 2≤b) gap
  have lo : 3≤a := by obtain ⟨i,hi⟩ := oa; omega
  have ab := exponent_lt (by omega : 2<r) ht split gap
  have exc : (a:ℤ)≠3 ∨ (k:ℤ)≠1 := by
    by_contra! eq
    have ob : Odd b := by rw [show b=7 by omega]; decide
    have nd := three_not_dvd hp hr (by omega) (by omega) oa ob (by omega) split gap
    exact nd (by omega)
  have gm : g ≤ m := factor ▸ Nat.le_mul_of_pos_right _ (by omega)
  have cover : g≤b*t := by
    have div : g∣p+1 := split ▸ dvd_mul_right _ _
    have e := adaptive_gap pl rl ha oa div (dvd_rfl : g∣r-1) gap
    have z : g^2≤b*m := e.trans (max_le (Nat.mul_le_mul_right m ab.le) (Nat.mul_le_mul_left b gm))
    apply Nat.le_of_mul_le_mul_left (c:=g) _ gp
    calc g*g = g^2 := by ring
         _ ≤ b*m := z
         _ = g*(b*t) := by rw [factor]; ring
  have cong : r^7 ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by push_cast; exact period)
  have big : 1<r^7 := one_lt_pow₀ hr.one_lt (by decide)
  obtain ⟨C,hC⟩ := (Nat.modEq_iff_dvd' big.le).mp cong.symm
  have lift : r^7=1+m*C := by omega
  have cp : 0<C := by by_contra! bad; rw [show C=0 by omega,mul_zero] at lift; omega
  have lowX : m ≤ m*C := Nat.le_mul_of_pos_right _ cp
  have upX : m*C≤(2*g)^7 := (show m*C≤r^7 by omega).trans
    (Nat.pow_le_pow_left (show r≤2*g by dsimp [g]; omega) 7)
  have zgap : (1+(m:ℤ)*C)^k=2-(1-(m:ℤ))^a := by
    have left : 1+(m:ℤ)*C=(r:ℤ)^7 := by exact_mod_cast lift.symm
    have neg : 1-(m:ℤ)= -(p:ℤ) := by dsimp [m]; ring
    rw [left,←pow_mul,←bk,neg,oa.neg_pow]
    have z : (p:ℤ)^a+2=(r:ℤ)^b := by exact_mod_cast gap
    linarith
  have a3 : 3≤(a:ℤ) := by exact_mod_cast lo
  have k1 : 1≤(k:ℤ) := by exact_mod_cast hk
  have le : (a:ℤ)≤b := by exact_mod_cast ab.le
  have bk' : (b:ℤ)=7*k := by exact_mod_cast bk
  have g1 : 1≤(g:ℤ) := by exact_mod_cast gp
  have sp : (m:ℤ)=g*t := by exact_mod_cast factor
  have xu : (m:ℤ)*C≤(2*(g:ℤ))^7 := by exact_mod_cast upX
  have lg : 128*(b:ℤ)^6<t := by exact_mod_cast large
  have small := cubic_small a3 k1 le bk' g1 (by exact_mod_cast (show 1≤t by omega)) sp
    (by exact_mod_cast cover) (by positivity) xu lg
  have eq := Int.eq_zero_of_abs_lt_dvd (cubic_divides zgap) small
  have d := coefficient_divides mp zgap (sub_eq_zero.mp eq)
  have next := fourth_small a3 k1 le bk' exc g1 sp (by exact_mod_cast lowX) xu lg
  exact (not_lt_of_ge (Int.le_of_dvd next.1 d)) next.2

/-- No common residue-class assumptions, order hypothesis or logarithm estimate are needed here. -/
theorem no_b_seven_large {p r a t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (ht : 15059072<t) (split : p+1=(r-1)*t) :
    p^a+2≠r^7 := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha (by decide : 2≤7) gap
  have per := lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap
  have bound := septic_quotient_bound hp hr pl rl ha (by decide : 0<1) (by decide : 7=7*1)
    (by omega) split per gap
  omega

/-- Complete order-seven exclusion in the large-quotient range. -/
theorem no_order_seven (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ht : 10^37≤t)
    (split : p+1=(r-1)*t) (ord : orderOf (r:ZMod (p+1))=7) : p^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have db := orderOf_dvd_of_pow_eq_one (lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap)
  rw [ord] at db
  obtain ⟨k,bk⟩ := db
  have period : (r:ZMod (p+1))^7=1 := ord ▸ pow_orderOf_eq_one _
  have bound := septic_quotient_bound hp hr pl rl ha (by omega) bk (by omega) split period gap
  have bb := (quotient_bounds paper hp hr pl rl ha hb (by omega) split gap).2.2.2
  have power := pow_lt_pow_left₀ bb (Nat.cast_nonneg b) (by decide : (6:ℕ)≠0)
  have cap := sixth_power_box ht
  have nec : (t:ℝ)≤128*(b:ℝ)^6 := by exact_mod_cast bound
  linarith only [power,cap,nec]

theorem nine_le_order (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (ht : 10^37≤t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : 9≤orderOf (r:ZMod (p+1)) := by
  have seven := OrderFive.seven_le_order paper hp hr pl rl ha hb ob (by omega) split gap
  have ne : orderOf (r:ZMod (p+1))≠7 := fun h => no_order_seven paper hp hr pl rl ha hb ht split h gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have odd : Odd (orderOf (r:ZMod (p+1))) :=
    ob.of_dvd_nat (orderOf_dvd_of_pow_eq_one (lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap))
  obtain ⟨i,hi⟩ := odd
  omega

theorem mirror_seventh_exclusion (paper : PaperTwoLogs) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lp : p ≡ K-1 [MOD K]) (ur : r ≡ 1 [MOD K]) (ha : 2≤a) (hb : 2≤b)
    (div : r-1∣p+1) (ord : orderOf (r:ZMod (p+1))=7) : p^a+2≠r^b := by
  intro gap
  obtain ⟨_,_,pl,rl⟩ := class_facts hr lp ur
  have pos : 0<r-1 := by omega
  have gd := Nat.gcd_eq_right div
  obtain ⟨t,split⟩ := div
  have size := reduced_cofactors_gt paper hp hr lp ur ha hb gap
  dsimp only at size
  rw [gd,split,Nat.mul_div_cancel_left _ pos,Nat.div_self pos] at size
  exact no_order_seven paper hp hr pl rl ha hb (by omega) split ord gap

end A113609.OrderSeven
