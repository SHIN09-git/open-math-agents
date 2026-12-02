import GapStructure

/-! # The smaller power is a square: the only prime-power pair is 25,27 -/
namespace A113609.GeneralGap
open Pell

/-- Reduction of positive binary quadratic forms of determinant 2. -/
private theorem det_two (N : ℤ) (a : ℕ) (h c u v : ℤ) (ha : 0<a)
    (hd : (a:ℤ)*c=h^2+2) (hn : N=(a:ℤ)*u^2+2*h*u*v+c*v^2) :
    ∃ s t : ℤ, N=s^2+2*t^2 := by
  induction a using Nat.strong_induction_on generalizing h c u v with
  | h a ih =>
    let k := h.bdiv a
    let e := h.bmod a
    let g := c-2*h*k+(a:ℤ)*k^2
    let w := u+k*v
    have he : e=h-(a:ℤ)*k := Int.bmod_eq_self_sub_mul_bdiv h a
    have hl : -(a:ℤ)≤2*e := by have := Int.le_bmod (x:=h) ha; dsimp [e]; omega
    have hu : 2*e≤(a:ℤ) := by have := Int.bmod_lt (x:=h) ha; dsimp [e]; omega
    have hg : (a:ℤ)*g=e^2+2 := by rw [he]; dsimp [g]; linear_combination hd
    have hv : N=(a:ℤ)*w^2+2*e*w*v+g*v^2 := by rw [he]; dsimp [w,g]; linear_combination hn
    have haz : 0<(a:ℤ) := by exact_mod_cast ha
    by_cases hsmall : a=1
    · have h0 : e=0 := by omega
      have h2 : g=2 := by simpa [hsmall,h0] using hg
      exact ⟨w,v,by simpa [hsmall,h0,h2] using hv⟩
    have hpos : 0<g := by
      by_contra! hnon
      nlinarith only [hg,mul_nonpos_of_nonneg_of_nonpos haz.le hnon,sq_nonneg e]
    have hlt : g<(a:ℤ) := by
      by_contra! hle
      have hsq := mul_nonneg (show 0≤(a:ℤ)-2*e by omega) (show 0≤(a:ℤ)+2*e by omega)
      have h4 := mul_nonneg (show 0≤(a:ℤ)-2 by omega) (show 0≤(a:ℤ)+2 by omega)
      nlinarith only [hg,hsq,h4,mul_le_mul_of_nonneg_left hle haz.le]
    apply ih g.toNat (by omega) e (a:ℤ) v w (by omega)
    · rw [Int.toNat_of_nonneg hpos.le,mul_comm g]; exact hg
    · rw [Int.toNat_of_nonneg hpos.le]; linear_combination hv

private theorem descend_square {r j : ℕ} (hr : r.Prime) (hr2 : 2<r) (X : ℤ)
    (hn : X^2+2=(r:ℤ)^(2*j+1)) : ∃ s : ℤ, (r:ℤ)=s^2+2 := by
  have hdet : (r:ℤ)*(r:ℤ)^(2*j)=X^2+2 := by rw [←pow_succ']; exact hn.symm
  obtain ⟨s,t,hs⟩ := det_two (r:ℤ) r X ((r:ℤ)^(2*j)) 1 0 hr.pos hdet (by ring)
  have h1 : ¬(r:ℤ)∣1 := fun hd =>
    (by exact_mod_cast (show 1<r by omega) : (1:ℤ)<r).not_ge (Int.le_of_dvd (by decide) hd)
  have ht : ¬(r:ℤ)∣t := by
    intro hd
    have hsum : (r:ℤ)∣s^2+2*t^2 := hs ▸ dvd_rfl
    have hpart : (r:ℤ)∣2*t^2 := dvd_mul_of_dvd_right
      (hd.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have hds := (Nat.prime_iff_prime_int.1 hr).dvd_of_dvd_pow (by simpa using dvd_sub hsum hpart :
      (r:ℤ)∣s^2)
    obtain ⟨v,hv⟩ := hd
    obtain ⟨u,hu⟩ := hds
    apply h1
    refine ⟨u^2+2*v^2,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)
    rw [hu,hv] at hs
    linear_combination hs
  have result := descend_representation (c:=1) (k:=1) (j:=j) hr hr2 (by decide) h1 (by decide) ht
    (X:=X) (by simpa using hn) (by simpa using hs)
  exact ⟨s,by simpa using result⟩

private theorem nine_of_divisor {a : ℕ} {z : ℤ} (hz : 3<z) (hd : z∣(3:ℤ)^a) : 9∣z := by
  lift z to ℕ using (by omega : 0≤z) with n
  have h : n∣3^a := by exact_mod_cast hd
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h
  have hi2 : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> simp_all
  rw [hi]
  exact_mod_cast (pow_dvd_pow 3 hi2)

private def fundamentalThree : Solution₁ 3 := Solution₁.mk 2 1 (by decide)

/-- A power of 3 of odd exponent >=3 equals a square plus 2 only at 27. -/
theorem square_plus_two_three {X : ℤ} (hX : 0<X) (j : ℕ)
    (h : X^2+2=(3:ℤ)^(2*j+3)) : X^2=25 := by
  let f := fundamentalThree
  have hf : IsFundamental f := ⟨by decide,by decide,fun {u} hx => (show (2:ℤ)≤u.x by omega)⟩
  let Y := X*(3:ℤ)^(j+1)
  have norm : (X^2+1)^2-3*Y^2=1 := by
    have he : X^2+2=3*((3:ℤ)^(j+1))^2 := by
      rw [h,show 2*j+3=(j+1)*2+1 by omega,pow_succ',pow_mul]
    dsimp [Y]; linear_combination X^2*he
  let point := Solution₁.mk (X^2+1) Y norm
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg
    (show 0<point.x by change 0<X^2+1; positivity)
    (show 0≤point.y by change 0≤X*3^(j+1); positivity)
  let z := (f^3)^(n/3)
  let w := f^(n%3)
  have heq : point=z*w := by
    rw [hn]; dsimp [z,w]; rw [←pow_mul,←pow_add,Nat.div_add_mod]
  have hzy : (3:ℤ)∣z.y := (show (3:ℤ)∣(f^3).y by decide).trans (pell_y_dvd_power _ (f^3) _)
  have hzx : ¬(3:ℤ)∣z.x := by
    intro hd
    have d := dvd_sub (hd.trans (dvd_pow_self _ (by decide : 2≠0))) (dvd_mul_right (3:ℤ) (z.y^2))
    rw [z.prop] at d
    exact (by decide : ¬(3:ℤ)∣1) d
  have hpy : (3:ℤ)∣point.y := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j+1≠0)) X
  rw [heq,Solution₁.y_mul] at hpy
  have hw : (3:ℤ)∣w.y := by
    apply ((Nat.prime_iff_prime_int.1 Nat.prime_three).dvd_or_dvd _).resolve_left hzx
    simpa using dvd_sub hpy (dvd_mul_of_dvd_left hzy w.x)
  have hrem : n%3=0 := by
    by_contra hn0
    have alt : n%3=1 ∨ n%3=2 := by omega
    change (3:ℤ)∣(f^(n%3)).y at hw
    rcases alt with ha|ha <;> rw [ha] at hw
    · exact (by decide : ¬(3:ℤ)∣(f^1).y) hw
    · exact (by decide : ¬(3:ℤ)∣(f^2).y) hw
  let u := f^(n/3)
  have hthree : point=u^3 := by rw [hn]; dsimp [u]; rw [←pow_mul]; congr 1; omega
  have htrace : (u^3).x=4*u.x^3-3*u.x := by
    simp only [pow_succ,pow_zero,one_mul,Solution₁.x_mul,Solution₁.y_mul]
    linear_combination -3*u.x*u.prop
  have he : X^2+2=(u.x+1)*(2*u.x-1)^2 := by
    have eq : X^2+1=(u^3).x := congrArg Solution₁.x hthree
    rw [htrace] at eq
    linear_combination eq
  have hu : 0<u.x := Solution₁.x_pow_pos hf.x_pos _
  have hub : u.x≤2 := by
    by_contra! hlt
    have hd₁ : u.x+1∣(3:ℤ)^(2*j+3) := by rw [←h,he]; exact dvd_mul_right _ _
    have hd₂ : 2*u.x-1∣(3:ℤ)^(2*j+3) := by
      rw [←h,he]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
    have := nine_of_divisor (by omega) hd₁
    have := nine_of_divisor (by omega) hd₂
    omega
  have hu12 : u.x=1 ∨ u.x=2 := by omega
  rcases hu12 with hval|hval <;> rw [hval] at he <;> nlinarith

/-- If the smaller member is a proper square prime power and the other has
odd exponent at least 3, then the smaller member is 25. -/
theorem lower_square {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : 2<p) (hr2 : 2<r)
    (hne : p≠r) (gap : p^(2*(i+1))+2=r^(2*j+3)) : p^(2*(i+1))=25 := by
  let X : ℤ := (p:ℤ)^(i+1)
  have hX : 0<X := by dsimp [X]; positivity
  have hnorm : X^2+2=(r:ℤ)^(2*j+3) := by
    have hz : (p:ℤ)^(2*(i+1))+2=(r:ℤ)^(2*j+3) := by exact_mod_cast gap
    simpa only [X,←pow_mul,Nat.mul_comm 2 (i+1)] using hz
  by_cases hr3 : r=3
  · rw [hr3] at hnorm
    have h25 := square_plus_two_three hX j hnorm
    dsimp [X] at h25
    rw [←pow_mul,Nat.mul_comm (i+1) 2] at h25
    exact_mod_cast h25
  have rlarge : (3:ℤ)<r := by exact_mod_cast (show 3<r by omega)
  obtain ⟨s,hs⟩ := descend_square hr hr2 X (j:=j+1) (by rwa [show 2*(j+1)+1=2*j+3 by omega])
  let Y := X*(r:ℤ)^(j+1)
  have norm : (X^2+1)^2-(r:ℤ)*Y^2=1 := by
    have he : X^2+2=(r:ℤ)*((r:ℤ)^(j+1))^2 := by
      rw [hnorm,show 2*j+3=(j+1)*2+1 by omega,pow_succ',pow_mul]
    dsimp [Y]; linear_combination X^2*he
  let point := Solution₁.mk (X^2+1) Y norm
  have he : Even point.x := by
    have ho : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
    exact ((ho.pow (n:=i+1)).pow (n:=2)).add_odd (by decide : Odd (1:ℤ))
  have hf := A113609.fundamental_of_neighbors rlarge point
    (show 1<X^2+1 by nlinarith [sq_pos_of_pos hX]) (show 0<Y by dsimp [Y]; positivity) he
    hp hr hne (a:=2*(i+1)) (b:=2*j+3)
    (by change X^2+1-1=(p:ℤ)^(2*(i+1)); dsimp [X]; rw [←pow_mul,Nat.mul_comm (i+1) 2]; ring)
    (by change X^2+1+1=_; linarith only [hnorm])
  let short := Solution₁.mk ((r:ℤ)-1) s (show ((r:ℤ)-1)^2-(r:ℤ)*s^2=1 by rw [hs]; ring)
  have hmin : X^2+1≤(r:ℤ)-1 := hf.x_le_x (a:=short) (show 1<(r:ℤ)-1 by omega)
  have hlt : (r:ℤ)<(r:ℤ)^(2*j+3) := by
    calc
      (r:ℤ) = (r:ℤ)^1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ (by omega) (by omega)
  omega

end A113609.GeneralGap
