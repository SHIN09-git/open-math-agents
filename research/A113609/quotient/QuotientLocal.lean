import MirrorOrders
import Mathlib.NumberTheory.Multiplicity

/-! The quotient t = (p+1)/(r-1), including its prime-power divisors. -/
namespace A113609.Quotient
open Mirror

theorem order_and_class {p r t H : ℕ} (hr : 2<r) (ht : 1<t)
    (split : p+1=(r-1)*t) :
    (∃ b : ℕ, 2≤b ∧ Odd b ∧ (r:ZMod (p+1))^b=1 ∧ 2*b∣H) ↔
    Odd (orderOf (r:ZMod (p+1))) ∧ 2*orderOf (r:ZMod (p+1))∣H := by
  let D := orderOf (r:ZMod (p+1))
  have ge : r≤p := by
    have hh := Nat.mul_le_mul_left (r-1) (show 2≤t by omega)
    omega
  have different : (r:ZMod (p+1))≠1 := by
    intro h
    have eq := (ZMod.natCast_eq_natCast_iff r 1 _).mp (by simpa using h)
    change r%(p+1)=1%(p+1) at eq
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    omega
  constructor
  · rintro ⟨b,hb,ob,pow,cls⟩
    have hd := orderOf_dvd_of_pow_eq_one pow
    exact ⟨ob.of_dvd_nat hd,(Nat.mul_dvd_mul_left 2 hd).trans cls⟩
  · rintro ⟨od,hd⟩
    have hn : D≠1 := fun h => different (orderOf_eq_one_iff.mp h)
    have pos : 0<D := od.pos
    exact ⟨D,by omega,od,pow_orderOf_eq_one _,hd⟩

private theorem not_dvd_base {q p : ℕ} (hq : q.Prime) (h : q∣p+1) : ¬q∣p := by
  intro hh
  exact hq.not_dvd_one ((Nat.dvd_add_right hh).mp h)

/-- At every odd prime dividing r-1, b has exactly the valuation of t. -/
theorem shared_valuation {p r a b t l : ℕ} (hp : 0<p) (hr : 1<r)
    (oa : Odd a) (hb : 0<b) (ht : 0<t) (split : p+1=(r-1)*t)
    (hl : l.Prime) (ol : Odd l) (dr : l∣r-1) (gap : p^a+2=r^b) :
    ¬l∣a ∧ padicValNat l b=padicValNat l t := by
  have : Fact l.Prime := ⟨hl⟩
  have dp : l∣p+1 := split ▸ dvd_mul_of_dvd_left dr _
  have nr : ¬l∣r := by
    intro h
    exact hl.not_dvd_one ((Nat.dvd_add_right dr).mp (by simpa [Nat.sub_add_cancel hr.le] using h))
  have plus := padicValNat.pow_add_pow ol dp (not_dvd_base hl dp) oa
  have minus := padicValNat.pow_sub_pow ol hr dr nr hb.ne'
  simp only [one_pow] at plus minus
  rw [show r^b-1=p^a+1 by omega,plus,split,padicValNat.mul (by omega) ht.ne'] at minus
  have cop := GeneralGap.exponents_coprime hp oa.pos gap
  have na : ¬l∣a := by
    intro u
    have va := one_le_padicValNat_of_dvd oa.pos.ne' u
    have v := (dvd_iff_padicValNat_ne_zero hb.ne').mpr (by omega : padicValNat l b≠0)
    exact hl.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd u v)
  exact ⟨na,by simpa [padicValNat.eq_zero_of_not_dvd na] using (show
    padicValNat l b=padicValNat l t+padicValNat l a by omega)⟩

/-- A local order factor already present in r-1 must divide the quotient. -/
theorem order_factor_forces_quotient {p r a b t q l : ℕ} (hp : 0<p) (hr : 1<r)
    (oa : Odd a) (hb : 0<b) (ht : 0<t) (split : p+1=(r-1)*t)
    (dq : q∣t) (hl : l.Prime) (ol : Odd l) (dr : l∣r-1)
    (forced : l∣orderOf (r:ZMod q)) (gap : p^a+2=r^b) : l∣t := by
  have : Fact l.Prime := ⟨hl⟩
  have modpow := lower_neighbor_power (split ▸ dvd_mul_of_dvd_right dq _) oa gap
  have db := forced.trans (orderOf_dvd_of_pow_eq_one modpow)
  have val := (shared_valuation hp hr oa hb ht split hl ol dr gap).2
  exact (dvd_iff_padicValNat_ne_zero ht.ne').mpr (val ▸ (dvd_iff_padicValNat_ne_zero hb.ne').mp db)

/-- With q larger than both exponents, its exact multiplicity in t can be
read off from the single Fermat power of r. -/
theorem large_prime_valuation {p r a b t q : ℕ} (hr : 1<r) (oa : Odd a)
    (hb : 0<b) (ht : 0<t) (split : p+1=(r-1)*t) (hq : q.Prime)
    (oq : Odd q) (dt : q∣t) (qa : a<q) (qb : b<q) (gap : p^a+2=r^b) :
    ¬q∣r-1 ∧ padicValNat q (r^(q-1)-1)=padicValNat q t := by
  have : Fact q.Prime := ⟨hq⟩
  have dp : q∣p+1 := split ▸ dvd_mul_of_dvd_right dt _
  have hp : 0<p := by
    by_contra! hz
    exact hq.not_dvd_one (by simpa [show p=0 by omega] using dp)
  have na : ¬q∣a := Nat.not_dvd_of_pos_of_lt oa.pos qa
  have nb : ¬q∣b := Nat.not_dvd_of_pos_of_lt hb qb
  have nr1 : ¬q∣r-1 := by
    intro d
    have v := (shared_valuation hp hr oa hb ht split hq oq d gap).2
    rw [padicValNat.eq_zero_of_not_dvd nb] at v
    exact (dvd_iff_padicValNat_ne_zero ht.ne').mp dt v.symm
  have pw := lower_neighbor_power dp oa gap
  have nz : (r:ZMod q)≠0 := by
    intro h
    simp [h,zero_pow hb.ne'] at pw
  let D := orderOf (r:ZMod q)
  have df : D∣q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have db : D∣b := orderOf_dvd_of_pow_eq_one pw
  have dpos : 0<D := Nat.pos_of_dvd_of_pos db hb
  have zpos : 1<r^D := one_lt_pow₀ hr dpos.ne'
  have congr : r^D ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by push_cast; exact pow_orderOf_eq_one (r:ZMod q))
  have dz : q∣r^D-1 := (Nat.modEq_iff_dvd' zpos.le).mp congr.symm
  have nz' : ¬q∣r^D := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right dz).mp (by simpa [Nat.sub_add_cancel zpos.le] using h))
  have lift (n : ℕ) (npos : 0<n) (div : D∣n) (nd : ¬q∣n) :
      padicValNat q (r^n-1)=padicValNat q (r^D-1) := by
    obtain ⟨k,rfl⟩ := div
    have kn : ¬q∣k := fun u => nd (dvd_mul_of_dvd_right u _)
    have val := padicValNat.pow_sub_pow oq zpos dz nz' (n:=k) (by aesop)
    simpa only [one_pow,←pow_mul,padicValNat.eq_zero_of_not_dvd kn,add_zero] using val
  have qpos := hq.two_le
  have vf := lift (q-1) (by omega) df (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have vb := lift b hb db nb
  have add := padicValNat.pow_add_pow oq dp (not_dvd_base hq dp) oa
  simp only [one_pow,padicValNat.eq_zero_of_not_dvd na,add_zero] at add
  rw [←gap] at vb
  rw [show p^a+2-1=p^a+1 by omega,add,split,padicValNat.mul (by omega) ht.ne',
    padicValNat.eq_zero_of_not_dvd nr1,zero_add] at vb
  exact ⟨nr1,vf.trans vb.symm⟩

end A113609.Quotient
