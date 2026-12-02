import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int

/-! # Primitive representations by 5s² + 2t²

Reduction of forms of discriminant −40 and a determinant estimate give a
descent from a prime power to the prime itself. All variables in the forms
are integers, so both choices of signs are allowed. -/
namespace A113609.BaseFive

private def ReducedRep (N : ℤ) : Prop :=
  (∃ u v : ℤ, N=u^2+10*v^2) ∨ (∃ s t : ℤ, N=5*s^2+2*t^2)

private theorem small_form {a h c u v N : ℤ} (ha : 0<a) (ha3 : a≤3)
    (hl : -a≤2*h) (hu : 2*h≤a) (hd : a*c=h^2+10)
    (hn : N=a*u^2+2*h*u*v+c*v^2) : ReducedRep N := by
  interval_cases a
  · have hz : h=0 := by omega
    subst h
    have hc : c=10 := by nlinarith only [hd]
    subst c
    exact Or.inl ⟨u,v,by simpa using hn⟩
  · have hz : h=0 := by
      have lo : -1≤h := by omega
      have hi : h≤1 := by omega
      interval_cases h <;> norm_num at hd ⊢ <;> omega
    subst h
    have hc : c=5 := by nlinarith only [hd]
    subst c
    exact Or.inr ⟨v,u,by linarith only [hn]⟩
  · exfalso
    have lo : -1≤h := by omega
    have hi : h≤1 := by omega
    interval_cases h <;> norm_num at hd <;> omega

/-- Center the middle coefficient, then interchange the variables when the
leading coefficient exceeds 3. The determinant stays equal to 10. -/
private theorem reduce_form (N : ℤ) (a : ℕ) (h c u v : ℤ) (ha : 0<a)
    (hd : (a:ℤ)*c=h^2+10) (hn : N=(a:ℤ)*u^2+2*h*u*v+c*v^2) : ReducedRep N := by
  induction a using Nat.strong_induction_on generalizing h c u v with
  | h a ih =>
    let k := h.bdiv a
    let e := h.bmod a
    let g := c-2*h*k+(a:ℤ)*k^2
    let w := u+k*v
    have he : e=h-(a:ℤ)*k := Int.bmod_eq_self_sub_mul_bdiv h a
    have hl : -(a:ℤ)≤2*e := by have := Int.le_bmod (x:=h) ha; dsimp [e]; omega
    have hu : 2*e≤(a:ℤ) := by have := Int.bmod_lt (x:=h) ha; dsimp [e]; omega
    have hg : (a:ℤ)*g=e^2+10 := by rw [he]; dsimp [g]; linear_combination hd
    have hv : N=(a:ℤ)*w^2+2*e*w*v+g*v^2 := by rw [he]; dsimp [w,g]; linear_combination hn
    have haz : 0<(a:ℤ) := by exact_mod_cast ha
    by_cases hs : (a:ℤ)≤3
    · exact small_form haz hs hl hu hg hv
    have hgpos : 0<g := by
      by_contra! hnon
      nlinarith only [hg,mul_nonpos_of_nonneg_of_nonpos haz.le hnon,sq_nonneg e]
    have hglt : g<(a:ℤ) := by
      by_contra! hle
      have hsq := mul_nonneg (show 0≤(a:ℤ)-2*e by omega) (show 0≤(a:ℤ)+2*e by omega)
      have h16 := mul_nonneg (show 0≤(a:ℤ)-4 by omega) (show 0≤(a:ℤ)+4 by omega)
      nlinarith only [hg,hsq,h16,mul_le_mul_of_nonneg_left hle haz.le]
    apply ih g.toNat (by omega) e (a:ℤ) v w (by omega)
    · rw [Int.toNat_of_nonneg hgpos.le, mul_comm g]
      exact hg
    · rw [Int.toNat_of_nonneg hgpos.le]
      linear_combination hv

/-- A representation 5X²+2=r^(n+1) places r in the nonprincipal reduced
form. The other reduced form would make 2 a square modulo 5. -/
private theorem represent_base {r : ℕ} (hr : 0<r) (n : ℕ) (X : ℤ)
    (hN : 5*X^2+2=(r:ℤ)^(n+1)) : ∃ s t : ℤ, (r:ℤ)=5*s^2+2*t^2 := by
  have hdisc : (r:ℤ)*(5*(r:ℤ)^n)=(5*X)^2+10 := by
    rw [pow_succ] at hN
    linear_combination -5*hN
  obtain hp|hq := reduce_form (r:ℤ) r (5*X) (5*(r:ℤ)^n) 1 0 hr hdisc (by ring)
  · obtain ⟨u,v,hu⟩ := hp
    have hm := congrArg (fun z : ℤ => (z : ZMod 5)) hN
    have hform := congrArg (fun z : ℤ => (z : ZMod 5)) hu
    push_cast at hm hform
    rw [hform] at hm
    have he : ((u:ZMod 5)^(n+1))^2=2 := by
      rw [pow_right_comm]
      simpa only [show (5 : ZMod 5)=0 by decide, show (10 : ZMod 5)=0 by decide,
        zero_mul,zero_add,add_zero] using hm.symm
    exact False.elim ((by decide : ∀ z : ZMod 5, z^2≠2) _ he)
  · exact hq

/-- A multiple of D strictly shorter than D in squared absolute value is zero. -/
private theorem zero_of_dvd_small {D z : ℤ} (hd : D∣z) (h : z^2<D^2) : z=0 := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : k=0
  · simp [hk]
  have h1 : 1≤k^2 := sq_pos_of_ne_zero hk
  nlinarith only [h,mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

private theorem prime_coordinates {r : ℕ} (hr : r.Prime) (hr5 : 5<r) {s t : ℤ}
    (h : (r:ℤ)=5*s^2+2*t^2) : (¬(r:ℤ)∣s) ∧ (¬(r:ℤ)∣t) := by
  have hp : 5<(r:ℤ) := by exact_mod_cast hr5
  have hsq : (r:ℤ)<(r:ℤ)^2 := by
    nlinarith only [hp,mul_nonneg (show 0≤(r:ℤ)-2 by omega) (show 0≤(r:ℤ) by omega)]
  have nd (q : ℕ) (hq : q.Prime) (hlt : q<r) : ¬(q:ℤ)∣(r:ℤ) := by
    intro hd
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hr).1 (by exact_mod_cast hd))
  constructor
  · intro hd
    have hs : s=0 := zero_of_dvd_small hd (by nlinarith only [h,hsq,sq_nonneg s,sq_nonneg t])
    exact nd 2 Nat.prime_two (by omega) ⟨t^2, by simpa [hs] using h⟩
  · intro hd
    have ht : t=0 := zero_of_dvd_small hd (by nlinarith only [h,hsq,sq_nonneg s,sq_nonneg t])
    exact nd 5 (by decide) hr5 ⟨s^2, by simpa [ht] using h⟩

/-- Odd powers of s√5+t√−2 have coefficients U,V with t dividing V and
r not dividing V. The last congruence in the induction is tU=sV mod r. -/
private theorem odd_norm_power {r : ℕ} (hr : r.Prime) (hr5 : 5<r) {s t : ℤ}
    (h : (r:ℤ)=5*s^2+2*t^2) (j : ℕ) :
    ∃ U V : ℤ, 5*U^2+2*V^2=(r:ℤ)^(2*j+1) ∧ t∣V ∧ ¬(r:ℤ)∣V ∧ (r:ℤ)∣t*U-s*V := by
  obtain ⟨hs,ht⟩ := prime_coordinates hr hr5 h
  have hp := Nat.prime_iff_prime_int.1 hr
  have h2 : ¬(r:ℤ)∣2 := fun d => (by exact_mod_cast (show 2<r by omega) : (2:ℤ)<r).not_ge
    (Int.le_of_dvd (by decide) d)
  have h5 : ¬(r:ℤ)∣5 := fun d => (by exact_mod_cast hr5 : (5:ℤ)<r).not_ge
    (Int.le_of_dvd (by decide) d)
  have h20 : ¬(r:ℤ)∣20 := by
    intro d
    change (r:ℤ)∣2*2*5 at d
    exact ((hp.dvd_or_dvd ((hp.dvd_or_dvd d).resolve_right h5)).elim h2 h2)
  induction j with
  | zero => exact ⟨s,t,by simpa using h.symm,dvd_rfl,ht,by simp [mul_comm]⟩
  | succ j ih =>
    obtain ⟨U,V,hN,hV,hnV,hline⟩ := ih
    let A := (5*s^2-2*t^2)*U-4*s*t*V
    let B := 10*s*t*U+(5*s^2-2*t^2)*V
    refine ⟨A,B,?_,?_,?_,?_⟩
    · calc
        5*A^2+2*B^2 = (5*U^2+2*V^2)*(5*s^2+2*t^2)^2 := by dsimp [A,B]; ring
        _ = (r:ℤ)^(2*(j+1)+1) := by rw [hN,← h,← pow_add]; congr 1
    · obtain ⟨w,hw⟩ := hV
      exact ⟨10*s*U+(5*s^2-2*t^2)*w,by dsimp [B]; rw [hw]; ring⟩
    · intro hd
      have eq : 20*s^2*V=B-10*s*(t*U-s*V)+(r:ℤ)*V := by dsimp [B]; rw [h]; ring
      have bad : (r:ℤ)∣20*s^2*V := eq ▸ dvd_add (dvd_sub hd (dvd_mul_of_dvd_right hline _))
        (dvd_mul_right _ _)
      exact (hp.dvd_or_dvd ((hp.dvd_or_dvd bad).resolve_right hnV)).elim h20
        (fun d => hs (hp.dvd_of_dvd_pow d))
    · exact ⟨-(t*U+s*V), by dsimp [A,B]; rw [h]; ring⟩

/-- For two representations of the same prime power, the difference or sum
of the cross products is divisible by that entire power. Its absolute value
is too small for a nonzero multiple. -/
private theorem unit_coefficient {r : ℕ} (hr : r.Prime) (hr5 : 5<r) {X U V : ℤ} {b : ℕ}
    (hb : b≠0) (hnX : 5*X^2+2=(r:ℤ)^b) (hnU : 5*U^2+2*V^2=(r:ℤ)^b)
    (hV : ¬(r:ℤ)∣V) : V^2=1 := by
  have hp := Nat.prime_iff_prime_int.1 hr
  have hp5 : (5:ℤ)<r := by exact_mod_cast hr5
  have h2 : ¬(r:ℤ)∣2 := fun d => (by omega : (2:ℤ)<r).not_ge (Int.le_of_dvd (by decide) d)
  have h5 : ¬(r:ℤ)∣5 := fun d => hp5.not_ge (Int.le_of_dvd (by decide) d)
  have hX : ¬(r:ℤ)∣X := by
    intro hd
    have hsum : (r:ℤ)∣5*X^2+2 := hnX ▸ dvd_pow_self _ hb
    have hpart : (r:ℤ)∣5*X^2 := dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 2≠0))) _
    exact h2 (by simpa using dvd_sub hsum hpart)
  have hfac : (r:ℤ)^b∣(U-X*V)*(U+X*V) := by
    apply hp.pow_dvd_of_dvd_mul_left b h5
    exact ⟨1-V^2,by linear_combination hnU - V^2*hnX⟩
  have hnot : ¬ ((r:ℤ)∣U-X*V ∧ (r:ℤ)∣U+X*V) := by
    rintro ⟨hm,hn⟩
    have hsub : (r:ℤ)∣2*X*V := (show 2*X*V=(U+X*V)-(U-X*V) by ring) ▸ dvd_sub hn hm
    exact (hp.dvd_or_dvd ((hp.dvd_or_dvd hsub).resolve_right hV)).elim h2 hX
  have hpos : 0<(r:ℤ)^b := by positivity
  have bound (v : ℤ) (hv : 5*U^2+2*v^2=(r:ℤ)^b) : (U-X*v)^2<((r:ℤ)^b)^2 := by
    have hid : (5*X*U+2*v)^2 + 10*(U-X*v)^2 = ((r:ℤ)^b)^2 := by
      calc
        _ = (5*X^2+2)*(5*U^2+2*v^2) := by ring
        _ = _ := by rw [hnX,hv]; ring
    nlinarith only [hid,sq_nonneg (5*X*U+2*v),sq_nonneg (U-X*v),sq_pos_of_pos hpos]
  have he : U=X*V ∨ U= -(X*V) := by
    by_cases hm : (r:ℤ)∣U-X*V
    · have hpow := hp.pow_dvd_of_dvd_mul_right b (fun h => hnot ⟨hm,h⟩) hfac
      exact Or.inl (sub_eq_zero.mp (zero_of_dvd_small hpow (bound V hnU)))
    · have hpow := hp.pow_dvd_of_dvd_mul_left b hm hfac
      have hsmall := bound (-V) (by simpa only [neg_sq] using hnU)
      have hz := zero_of_dvd_small hpow (by simpa using hsmall)
      exact Or.inr (eq_neg_of_add_eq_zero_left hz)
  have usq : U^2=(X*V)^2 := by
    rcases he with h|h
    · rw [h]
    · rw [h, neg_sq]
  have eq : (r:ℤ)^b*V^2 = (r:ℤ)^b*1 := by
    calc
      (r:ℤ)^b*V^2 = (5*X^2+2)*V^2 := by rw [hnX]
      _ = 5*U^2+2*V^2 := by rw [usq]; ring
      _ = _ := by rw [hnU,mul_one]
  exact mul_left_cancel₀ hpos.ne' eq

/-- For an odd prime r>5, an odd power equal to 5X²+2 forces the prime
itself to be 5s²+2. This is weaker than the complete Lebesgue–Nagell
classification, and sufficient for the gap-two Pell obstruction. -/
theorem prime_descent {r : ℕ} (hr : r.Prime) (hr5 : 5<r) (j : ℕ) (X : ℤ)
    (hn : 5*X^2+2=(r:ℤ)^(2*j+1)) : ∃ s : ℤ, (r:ℤ)=5*s^2+2 := by
  obtain ⟨s,t,h⟩ := represent_base (by omega : 0<r) (2*j) X hn
  obtain ⟨U,V,hN,htV,hrV,_⟩ := odd_norm_power hr hr5 h j
  have h1 := unit_coefficient hr hr5 (by omega : 2*j+1≠0) hn hN hrV
  have ht1 : t ∣ (1:ℤ) := h1 ▸ htV.trans (dvd_pow_self _ (by decide : 2≠0))
  rcases Int.isUnit_eq_one_or (isUnit_of_dvd_one ht1) with h'|h' <;>
    exact ⟨s,by simpa [h'] using h⟩

end A113609.BaseFive
