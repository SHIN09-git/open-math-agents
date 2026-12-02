import PrimeQuotients
import OrderLift

/-! In the large-quotient range, order three modulo the whole lower
neighbour excludes every proper exponent pair, even if the class test passes. -/
namespace A113609.Quotient
open Real Mirror

private theorem cubic_window {r t M k : ℕ} (rl : 4≤r) (cover : r-1≤M*t)
    (room : 4≤M*t) (kbound : 2*k≤M) (box : M^2<t) (tp : 0<t) :
    k*(r^2+r+1)<(r-1)*t^2 := by
  have plus : r+3≤2*(M*t) := by omega
  have small : k*(r+3)<t^2 := calc
    k*(r+3) ≤ k*(2*(M*t)) := Nat.mul_le_mul_left _ plus
    _ = (2*k)*M*t := by ring
    _ ≤ M*M*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ kbound)
    _ < t^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right box tp
  have poly : r^2+r+1≤(r-1)*(r+3) := by
    have id : (r-1)*(r+3)+(r+3)=r*(r+3) := by
      rw [←Nat.succ_mul,show (r-1).succ=r by omega]
    nlinarith only [id,rl]
  calc k*(r^2+r+1) ≤ k*((r-1)*(r+3)) := Nat.mul_le_mul_left _ poly
       _ = (r-1)*(k*(r+3)) := by ring
       _ < (r-1)*t^2 := Nat.mul_lt_mul_of_pos_left small (by omega)

/-- The arithmetic part of the exclusion only needs the small exponent box. -/
theorem no_order_three_of_box {p r a b t : ℕ} (pl : 100≤p) (rl : 100≤r)
    (ha : 2≤a) (hb : 2≤b) (oa : Odd a) (ht : 3≤t) (split : p+1=(r-1)*t)
    (ord : orderOf (r:ZMod (p+1))=3) (box : (max a b)^2<t) : p^a+2≠r^b := by
  intro gap
  have pow := lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap
  have db := orderOf_dvd_of_pow_eq_one pow
  rw [ord] at db
  obtain ⟨k,bk⟩ := db
  have pow3 : (r:ZMod (p+1))^3=1 := ord ▸ pow_orderOf_eq_one _
  have congr : r^3 ≡ 1 [MOD p+1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by push_cast; exact pow3)
  have r3 : 1≤r^3 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨C,hC⟩ := (Nat.modEq_iff_dvd' r3).mp congr.symm
  have lift : r^3=1+(p+1)*C := by omega
  have rcube : r^3=1+(r-1)*(r^2+r+1) := by
    have z : (r-1)*(r^2+r+1)+(r^2+r+1)=r*(r^2+r+1) := by
      rw [←Nat.succ_mul,show (r-1).succ=r by omega]
    nlinarith only [z]
  have pos : 0<r-1 := by omega
  have factor : t*C=r^2+r+1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [←mul_assoc,←split]
    omega
  let M := max a b
  have am : a≤M := le_max_left _ _
  have bm : b≤M := le_max_right _ _
  have mt : M<t := (Nat.le_self_pow (by decide : 2≠0) M).trans_lt box
  have m1 : M≤M*t := Nat.le_mul_of_pos_right _ (by omega)
  have cover : r-1≤M*t := by
    have gd : r-1∣p+1 := split ▸ dvd_mul_right _ _
    have e := adaptive_gap pl rl ha oa gd dvd_rfl gap
    have amul : a*(p+1)≤(r-1)*(M*t) := by
      rw [split,show a*((r-1)*t)=(r-1)*(a*t) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ am)
    have bmul : b*(r-1)≤(r-1)*(M*t) := by
      rw [mul_comm b]; exact Nat.mul_le_mul_left _ (bm.trans m1)
    have h := e.trans (max_le amul bmul)
    rw [pow_two] at h
    exact Nat.le_of_mul_le_mul_left h pos
  have room : 4≤M*t := by omega
  have sm := cubic_window (by omega : 4≤r) cover room (by omega : 2*k≤M) box (by omega)
  have ltC : k*C<p+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    calc t*(k*C) = k*(r^2+r+1) := by rw [←factor]; ring
         _ < (r-1)*t^2 := sm
         _ = t*(p+1) := by rw [split]; ring
  have alt : a<p+1 := lt_of_lt_of_le (am.trans_lt mt) (split ▸ Nat.le_mul_of_pos_left t pos)
  have mod := square_lift (by omega : 0<r) oa lift (by simpa only [←bk] using gap :
    p^a+2=r^(3*k))
  change a%(p+1)=(k*C)%(p+1) at mod
  rw [Nat.mod_eq_of_lt alt,Nat.mod_eq_of_lt ltC] at mod
  have cp := GeneralGap.exponents_coprime (by omega : 0<p) oa.pos gap
  have d1 : k∣1 := cp.gcd_eq_one ▸ Nat.dvd_gcd (mod ▸ dvd_mul_right _ _) (bk ▸ dvd_mul_left _ _)
  have ko := Nat.dvd_one.mp d1
  have bi : b=3 := by omega
  obtain ⟨j,hj⟩ := oa
  have ge : 3≤a := by omega
  have pr : r<p := by
    have hh := Nat.mul_le_mul_left (r-1) ht
    omega
  have frac := Nat.pow_le_pow_right (by omega : 0<p) ge
  have strict := Nat.pow_lt_pow_left pr (by decide : 3≠0)
  rw [bi] at gap
  omega

/-- Every proper solution in the requested range has order different from three. -/
theorem no_order_three (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ht : 10^16≤t)
    (split : p+1=(r-1)*t) (ord : orderOf (r:ZMod (p+1))=3) : p^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  obtain ⟨_,_,ab,bb⟩ := quotient_bounds paper hp hr pl rl ha hb (by omega) split gap
  have cap : ((max a b:ℕ):ℝ)<7563*log t := by rw [Nat.cast_max]; exact max_lt ab bb
  have sq := mul_self_lt_mul_self (Nat.cast_nonneg (max a b) (α:=ℝ)) cap
  have bound := exponent_box ht
  have box : (max a b)^2<t := by
    exact_mod_cast (show ((max a b:ℕ):ℝ)^2<t by nlinarith only [sq,bound])
  exact no_order_three_of_box pl rl ha hb oa (by omega) split ord box gap

theorem five_le_order (paper : PaperTwoLogs) {p r a b t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (ht : 10^16≤t)
    (split : p+1=(r-1)*t) (gap : p^a+2=r^b) : 5≤orderOf (r:ZMod (p+1)) := by
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have pw := lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap
  have odd : Odd (orderOf (r:ZMod (p+1))) := ob.of_dvd_nat (orderOf_dvd_of_pow_eq_one pw)
  obtain ⟨j,hj⟩ := odd
  have three : orderOf (r:ZMod (p+1))≠3 := fun eq => no_order_three paper hp hr pl rl ha hb ht split eq gap
  have one : orderOf (r:ZMod (p+1))≠1 := by
    intro o
    have eq : r ≡ 1 [MOD p+1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa using orderOf_eq_one_iff.mp o)
    have gt := Nat.mul_le_mul_left (r-1) (show 3≤t by omega)
    change r%(p+1)=1%(p+1) at eq
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    omega
  by_contra! small
  have cases : orderOf (r:ZMod (p+1))=1 ∨ orderOf (r:ZMod (p+1))=3 := by omega
  exact cases.elim one three

end A113609.Quotient
