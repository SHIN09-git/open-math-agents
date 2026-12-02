import QuotientLocal
import QuotientSize
import OrderLift

/-! Interaction between the order test, the class divisor, and the size bound. -/
namespace A113609.Quotient
open Real Mirror

/-- Every odd prime factor q of the quotient forces a specific type of
odd prime divisor of the exponent and hence twice that prime in the class number. -/
theorem local_class_factor {p r a b t q H : ℕ} (hp : 0<p) (hr : 1<r) (oa : Odd a)
    (ob : Odd b) (ht : 0<t) (split : p+1=(r-1)*t) (hq : q.Prime) (oq : Odd q)
    (dt : q∣t) (cls : 2*b∣H) (gap : p^a+2=r^b) :
    ∃ l : ℕ, l.Prime ∧ Odd l ∧ (l=q ∨ l∣q-1) ∧ l∣b ∧ 2*l∣H := by
  have : Fact q.Prime := ⟨hq⟩
  have finish (l : ℕ) (hl : l.Prime) (choice : l=q ∨ l∣q-1) (db : l∣b) :
      l.Prime ∧ Odd l ∧ (l=q ∨ l∣q-1) ∧ l∣b ∧ 2*l∣H :=
    ⟨hl,ob.of_dvd_nat db,choice,db,(Nat.mul_dvd_mul_left 2 db).trans cls⟩
  by_cases dr : q∣r-1
  · have v := (shared_valuation hp hr oa ob.pos ht split hq oq dr gap).2
    have db := (dvd_iff_padicValNat_ne_zero ob.pos.ne').mpr
      (v ▸ (dvd_iff_padicValNat_ne_zero ht.ne').mp dt)
    exact ⟨q,finish q hq (Or.inl rfl) db⟩
  · have dp : q∣p+1 := split ▸ dvd_mul_of_dvd_right dt _
    have pw := lower_neighbor_power dp oa gap
    have nz : (r:ZMod q)≠0 := by
      intro h
      simp [h,zero_pow ob.pos.ne'] at pw
    have ne : (r:ZMod q)≠1 := by
      intro eq
      have mod : r ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
      exact dr ((Nat.modEq_iff_dvd' hr.le).mp mod.symm)
    let D := orderOf (r:ZMod q)
    have notone : D≠1 := fun e => ne (orderOf_eq_one_iff.mp e)
    obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd notone
    exact ⟨l,finish l hl (Or.inr (ld.trans (orderOf_dvd_of_pow_eq_one
      (ZMod.pow_card_sub_one_eq_one nz)))) (ld.trans (orderOf_dvd_of_pow_eq_one pw))⟩

/-- A large prime in t must have a nontrivial small odd order dividing half
the class number. Its valuation is also determined by r^(q-1)-1. -/
theorem large_prime_order_class (paper : PaperTwoLogs) {p r a b t q H : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b)
    (ob : Odd b) (ht : 10^8≤t) (split : p+1=(r-1)*t) (hq : q.Prime) (oq : Odd q)
    (dt : q∣t) (large : 7563*log t≤(q:ℝ)) (cls : 2*b∣H) (gap : p^a+2=r^b) :
    let D := orderOf (r:ZMod q)
    1<D ∧ Odd D ∧ D∣q-1 ∧ D∣b ∧ 2*D∣H ∧ (D:ℝ)<7563*log t ∧
      padicValNat q (r^(q-1)-1)=padicValNat q t := by
  have : Fact q.Prime := ⟨hq⟩
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  obtain ⟨_,_,ba,bb⟩ := quotient_bounds paper hp hr pl rl ha hb ht split gap
  have qa : a<q := by exact_mod_cast ba.trans_le large
  have qb : b<q := by exact_mod_cast bb.trans_le large
  obtain ⟨nd,val⟩ := large_prime_valuation hr.one_lt oa ob.pos (by omega) split hq oq dt qa qb gap
  have dp : q∣p+1 := split ▸ dvd_mul_of_dvd_right dt _
  have pw := lower_neighbor_power dp oa gap
  have nz : (r:ZMod q)≠0 := by intro h; simp [h,zero_pow ob.pos.ne'] at pw
  have notone : orderOf (r:ZMod q)≠1 := by
    intro one
    have eq := orderOf_eq_one_iff.mp one
    have h : r ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
    exact nd ((Nat.modEq_iff_dvd' hr.one_le).mp h.symm)
  have db := orderOf_dvd_of_pow_eq_one pw
  have odd := ob.of_dvd_nat db
  have pos := odd.pos
  exact ⟨by omega,odd,orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz),db,
    (Nat.mul_dvd_mul_left 2 db).trans cls,
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd ob.pos db) bb,val⟩

/-- A sufficiently large safe prime factor of t excludes every odd b. -/
theorem safe_prime_factor (paper : PaperTwoLogs) {p r a b t q l : ℕ} (hp : p.Prime)
    (hr : r.Prime) (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ob : Odd b)
    (ht : 10^8≤t) (split : p+1=(r-1)*t) (hq : q.Prime) (hl : l.Prime)
    (safe : q=2*l+1) (div : q∣t) (large : 15126*log t+1≤(q:ℝ)) : p^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have bound := (quotient_bounds paper hp hr pl rl ha hb ht split gap).2.2.2
  obtain ⟨u,hu,ou,choice,db,_⟩ := local_class_factor hp.pos hr.one_lt oa ob
    (by omega) split hq ⟨l,safe⟩ div (dvd_rfl : 2*b∣2*b) gap
  have ub : (u:ℝ)≤b := by exact_mod_cast Nat.le_of_dvd ob.pos db
  have hqr : (q:ℝ)=2*l+1 := by exact_mod_cast safe
  rcases choice with eq|sub
  · subst u
    linarith [log_natCast_nonneg t]
  · rw [show q-1=2*l by omega] at sub
    rcases hu.dvd_mul.mp sub with two|ell
    · have eq := (Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp two
      exact (show ¬Odd (2:ℕ) by decide) (eq ▸ ou)
    · have eq := (Nat.prime_dvd_prime_iff_eq hu hl).mp ell
      subst u
      linarith

theorem safe_prime_quotient (paper : PaperTwoLogs) {p r a b t l : ℕ} (hp : p.Prime)
    (hr : r.Prime) (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (ob : Odd b)
    (ht : 10^8≤t) (split : p+1=(r-1)*t) (qt : t.Prime) (hl : l.Prime)
    (safe : t=2*l+1) : p^a+2≠r^b :=
  safe_prime_factor paper hp hr pl rl ha hb ob ht split qt hl safe dvd_rfl (threshold_lt ht).le

/-- For this entire range of t, each lifted residue C leaves at most one
coprime numerator and positive denominator in the exponent bounds. -/
theorem one_lifted_candidate {p r t a k a' k' C : ℕ} (hr : 1<r) (ht : 10^16≤t)
    (split : p+1=(r-1)*t) (kpos : 0<k) (cp : a.Coprime k) (cp' : a'.Coprime k')
    (h : a ≡ k*C [MOD p+1]) (h' : a' ≡ k'*C [MOD p+1])
    (ba : (a:ℝ)<7563*log t) (bk : (k:ℝ)<7563*log t)
    (ba' : (a':ℝ)<7563*log t) (bk' : (k':ℝ)<7563*log t) : a=a' ∧ k=k' := by
  have tm : t≤p+1 := split ▸ Nat.le_mul_of_pos_left t (by omega)
  have cross (i j : ℕ) (hi : (i:ℝ)<7563*log t) (hj : (j:ℝ)<7563*log t) : i*j<p+1 := by
    have z := mul_lt_mul'' hi hj (Nat.cast_nonneg i) (Nat.cast_nonneg j)
    have e := exponent_box ht
    have v : (i:ℝ)*j<t := by nlinarith only [z,e]
    exact lt_of_lt_of_le (by exact_mod_cast v) tm
  exact unique_small_pair kpos cp cp' h h' (cross a k' ba bk') (cross a' k ba' bk)

end A113609.Quotient
