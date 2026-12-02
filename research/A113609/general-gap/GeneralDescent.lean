import GapTwo
import Mathlib.Data.Nat.Prime.Int

/-! # A primitive representation obstruction for both parities of the larger exponent -/
namespace A113609.GeneralGap
open Pell

private theorem zero_of_short_multiple {D z : ℤ} (hd : D∣z) (h : z^2<D^2) : z=0 := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : k=0
  · simp [hk]
  have h1 : 1≤k^2 := sq_pos_of_ne_zero hk
  nlinarith only [h,mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

/-- Odd powers preserve primitivity at r in the second coefficient. -/
private theorem odd_power_rep {p r k : ℕ} (hr : r.Prime) (hr2 : 2<r) (hk : k≠0)
    (hrp : ¬(r:ℤ)∣p) {s t : ℤ} (ht : ¬(r:ℤ)∣t)
    (h : (r:ℤ)^k=(p:ℤ)*s^2+2*t^2) (j : ℕ) :
    ∃ U V : ℤ, (p:ℤ)*U^2+2*V^2=((r:ℤ)^k)^(2*j+1) ∧
      t∣V ∧ ¬(r:ℤ)∣V ∧ (r:ℤ)∣t*U-s*V := by
  have prime := Nat.prime_iff_prime_int.1 hr
  have htwo : ¬(r:ℤ)∣2 := fun hd =>
    (by exact_mod_cast hr2 : (2:ℤ)<r).not_ge (Int.le_of_dvd (by decide) hd)
  have h4p : ¬(r:ℤ)∣4*p := by
    intro hd
    have h4 := (prime.dvd_or_dvd hd).resolve_right hrp
    exact (prime.dvd_or_dvd (show (r:ℤ)∣2*2 from h4)).elim htwo htwo
  have hR : (r:ℤ)∣(r:ℤ)^k := dvd_pow_self _ hk
  have hs : ¬(r:ℤ)∣s := by
    intro hd
    have hsum : (r:ℤ)∣(p:ℤ)*s^2+2*t^2 := h ▸ hR
    have hpart : (r:ℤ)∣(p:ℤ)*s^2 := dvd_mul_of_dvd_right
      (hd.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have hbad : (r:ℤ)∣2*t^2 := by simpa using dvd_sub hsum hpart
    exact ht (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd hbad).resolve_left htwo))
  induction j with
  | zero => exact ⟨s,t,by simpa using h.symm,dvd_rfl,ht,by simp [mul_comm]⟩
  | succ j ih =>
    obtain ⟨U,V,hN,hV,hnV,hline⟩ := ih
    let A := ((p:ℤ)*s^2-2*t^2)*U-4*s*t*V
    let B := 2*(p:ℤ)*s*t*U+((p:ℤ)*s^2-2*t^2)*V
    refine ⟨A,B,?_,?_,?_,?_⟩
    · calc
        (p:ℤ)*A^2+2*B^2 = ((p:ℤ)*U^2+2*V^2)*((p:ℤ)*s^2+2*t^2)^2 := by dsimp [A,B]; ring
        _ = _ := by rw [hN,← h,← pow_add]; congr 1
    · obtain ⟨w,hw⟩ := hV
      exact ⟨2*(p:ℤ)*s*U+((p:ℤ)*s^2-2*t^2)*w,by dsimp [B]; rw [hw]; ring⟩
    · intro hd
      have id : 4*(p:ℤ)*s^2*V=B-2*p*s*(t*U-s*V)+(r:ℤ)^k*V := by dsimp [B]; rw [h]; ring
      have bad : (r:ℤ)∣4*(p:ℤ)*s^2*V := by
        rw [id]
        exact dvd_add (dvd_sub hd (dvd_mul_of_dvd_right hline _)) (dvd_mul_of_dvd_left hR _)
      exact (prime.dvd_or_dvd ((prime.dvd_or_dvd bad).resolve_right hnV)).elim h4p
        (fun d => hs (prime.dvd_of_dvd_pow d))
    · have id : t*A-s*B=(r:ℤ)^k*(-(t*U+s*V)) := by dsimp [A,B]; rw [h]; ring
      rw [id]
      exact dvd_mul_of_dvd_left hR _

/-- Uniqueness up to signs when one representation has second coordinate 1. -/
private theorem unit_coeff {p r : ℕ} (hr : r.Prime) (hr2 : 2<r) (hp : 0<p)
    (hrp : ¬(r:ℤ)∣p) {X U V : ℤ} {b : ℕ} (hb : b≠0)
    (hnX : (p:ℤ)*X^2+2=(r:ℤ)^b) (hnU : (p:ℤ)*U^2+2*V^2=(r:ℤ)^b)
    (hV : ¬(r:ℤ)∣V) : V^2=1 := by
  have prime := Nat.prime_iff_prime_int.1 hr
  have hpz : (0:ℤ)<p := by exact_mod_cast hp
  have htwo : ¬(r:ℤ)∣2 := fun hd =>
    (by exact_mod_cast hr2 : (2:ℤ)<r).not_ge (Int.le_of_dvd (by decide) hd)
  have hX : ¬(r:ℤ)∣X := by
    intro hd
    have hsum : (r:ℤ)∣(p:ℤ)*X^2+2 := hnX ▸ dvd_pow_self _ hb
    have hpart : (r:ℤ)∣(p:ℤ)*X^2 := dvd_mul_of_dvd_right
      (hd.trans (dvd_pow_self _ (by decide : 2≠0))) _
    exact htwo (by simpa using dvd_sub hsum hpart)
  have hfac : (r:ℤ)^b∣(U-X*V)*(U+X*V) := by
    apply prime.pow_dvd_of_dvd_mul_left b hrp
    exact ⟨1-V^2,by linear_combination hnU - V^2*hnX⟩
  have hnot : ¬ ((r:ℤ)∣U-X*V ∧ (r:ℤ)∣U+X*V) := by
    rintro ⟨hm,hn⟩
    have hd : (r:ℤ)∣2*X*V := (show 2*X*V=(U+X*V)-(U-X*V) by ring) ▸ dvd_sub hn hm
    exact (prime.dvd_or_dvd ((prime.dvd_or_dvd hd).resolve_right hV)).elim htwo hX
  have hpos : 0<(r:ℤ)^b := by positivity
  have bound (v : ℤ) (hv : (p:ℤ)*U^2+2*v^2=(r:ℤ)^b) : (U-X*v)^2<((r:ℤ)^b)^2 := by
    have hid : ((p:ℤ)*X*U+2*v)^2 + 2*p*(U-X*v)^2 = ((r:ℤ)^b)^2 := by
      calc
        _ = ((p:ℤ)*X^2+2)*((p:ℤ)*U^2+2*v^2) := by ring
        _ = _ := by rw [hnX,hv]; ring
    have hw := mul_le_mul_of_nonneg_right (show (2:ℤ)≤2*p by omega) (sq_nonneg (U-X*v))
    nlinarith only [hid,hw,sq_nonneg ((p:ℤ)*X*U+2*v),sq_nonneg (U-X*v),sq_pos_of_pos hpos]
  have signed : U=X*V ∨ U= -(X*V) := by
    by_cases hm : (r:ℤ)∣U-X*V
    · have hd := prime.pow_dvd_of_dvd_mul_right b (fun h => hnot ⟨hm,h⟩) hfac
      exact Or.inl (sub_eq_zero.mp (zero_of_short_multiple hd (bound V hnU)))
    · have hd := prime.pow_dvd_of_dvd_mul_left b hm hfac
      have hbnd := bound (-V) (by simpa only [neg_sq] using hnU)
      exact Or.inr (eq_neg_of_add_eq_zero_left (zero_of_short_multiple hd (by simpa using hbnd)))
  have usq : U^2=(X*V)^2 := by
    rcases signed with he|he
    · rw [he]
    · rw [he,neg_sq]
  apply mul_left_cancel₀ hpos.ne'
  calc
    (r:ℤ)^b*V^2 = ((p:ℤ)*X^2+2)*V^2 := by rw [hnX]
    _ = (p:ℤ)*U^2+2*V^2 := by rw [usq]; ring
    _ = _ := by rw [hnU,mul_one]

/-- A primitive representation at a divisor of the exponent descends with
second coefficient of absolute value one. The coefficient c can also be 1. -/
theorem descend_representation {c r k j : ℕ} (hr : r.Prime) (hr2 : 2<r) (hc : 0<c)
    (hrc : ¬(r:ℤ)∣c) (hk : 0<k) {X s t : ℤ} (ht : ¬(r:ℤ)∣t)
    (hN : (c:ℤ)*X^2+2=(r:ℤ)^(k*(2*j+1))) (h : (r:ℤ)^k=(c:ℤ)*s^2+2*t^2) :
    (r:ℤ)^k=(c:ℤ)*s^2+2 := by
  obtain ⟨U,V,hn,htV,hrV,_⟩ := odd_power_rep hr hr2 hk.ne' hrc ht h j
  rw [← pow_mul] at hn
  have hu := unit_coeff hr hr2 hc hrc (by positivity : k*(2*j+1)≠0) hN hn hrV
  have ht1 : t∣(1:ℤ) := hu ▸ htV.trans (dvd_pow_self _ (by decide : 2≠0))
  rcases Int.isUnit_eq_one_or (isUnit_of_dvd_one ht1) with he|he <;> simpa [he] using h

/-- If a proper odd power of r^k is p^(2i+1)+2, r^k cannot already have a
primitive representation by p s²+2t². There is no parity restriction on k. -/
theorem no_earlier_representation {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : 2<p) (hr2 : 2<r) (hne : p≠r) (hk : 0<k) (i j : ℕ) (hj : 0<j)
    (hg : p^(2*i+1)+2=r^(k*(2*j+1))) {s t : ℤ} (ht : ¬(r:ℤ)∣t) :
    (r:ℤ)^k ≠ (p:ℤ)*s^2+2*t^2 := by
  intro h
  have hrp : ¬(r:ℤ)∣p := by
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).1 (by exact_mod_cast hd)).symm
  let R : ℤ := (r:ℤ)^k
  let X : ℤ := (p:ℤ)^i
  let L : ℤ := (p:ℤ)^(2*i+1)
  have hR : 2<R := by
    have h₁ : (r:ℤ)≤(r:ℤ)^k := by
      calc
        (r:ℤ) = (r:ℤ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1≤r by omega)) hk
    dsimp [R]; omega
  have hz : L+2=(r:ℤ)^(k*(2*j+1)) := by dsimp [L]; exact_mod_cast hg
  have hgap : L+2=R^(2*j+1) := by simpa only [R,← pow_mul] using hz
  have hX : L=(p:ℤ)*X^2 := by dsimp [L,X]; rw [pow_succ',Nat.mul_comm 2 i,pow_mul]
  have hsmall : R=(p:ℤ)*s^2+2 :=
    descend_representation (j:=j) hr hr2 hp.pos hrp hk ht (X:=X) (by rwa [←hX]) h
  let D : ℤ := (p:ℤ)*R
  let Y := X*R^j
  have hlarge : 3<D := by
    dsimp [D]
    have hpz : (2:ℤ)<p := by exact_mod_cast hp2
    nlinarith [mul_nonneg (show 0≤(p:ℤ)-2 by omega) (show 0≤R-2 by omega)]
  have hfac : L*(L+2)=D*Y^2 := by
    rw [hgap,hX,pow_succ' R (2*j),Nat.mul_comm 2 j,pow_mul R j 2]
    dsimp [D,Y]; ring
  have norm : (L+1)^2-D*Y^2=1 := by nlinarith only [hfac]
  let point := Solution₁.mk (L+1) Y norm
  have hLpos : 0<L := by dsimp [L]; positivity
  have hYpos : 0<Y := by dsimp [Y,X]; positivity
  have he : Even point.x := by
    have ho : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
    exact (ho.pow (n:=2*i+1)).add_odd (by decide : Odd (1:ℤ))
  have hf := A113609.fundamental_of_neighbors hlarge point (show 1<L+1 by omega) hYpos he
    hp hr hne (a:=2*i+1) (b:=k*(2*j+1)) (by change L+1-1=L; ring)
    (show L+1+1=(r:ℤ)^(k*(2*j+1)) by linarith only [hz])
  have hsNorm : (R-1)^2-D*s^2=1 := by dsimp [D]; rw [hsmall]; ring
  let short := Solution₁.mk (R-1) s hsNorm
  have hmin : L+1 ≤ R-1 := hf.x_le_x (a:=short) (show 1<R-1 by omega)
  have hlt : R < R^(2*j+1) := by
    calc
      R = R^1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ (by omega) (by omega)
  omega

end A113609.GeneralGap
