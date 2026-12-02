import GeneralDescent
import Mathlib.GroupTheory.OrderOfElement

/-! # The exact order forced by a representation, and the upper-square Pell test -/
namespace A113609.GeneralGap
open Pell

/-- The concrete ideal-class application uses z equal to the class of the
ramified ideal at 2. The representation hypothesis states exactly the
arithmetic identification needed from the quadratic ring. -/
theorem exact_order {G : Type*} [Group G] [Finite G] {g z : G} {p r b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp2 : 2<p) (hr2 : 2<r) (hne : p≠r)
    (i : ℕ) (gap : p^(2*i+1)+2=r^b) (hz : z^2=1) (hnz : z≠1) (hgb : g^b=z)
    (rep : ∀ k : ℕ, 0<k → g^k=z →
      ∃ s t : ℤ, ¬(r:ℤ)∣t ∧ (r:ℤ)^k=(p:ℤ)*s^2+2*t^2) :
    orderOf g=2*b := by
  have hpos := orderOf_pos g
  have dh : orderOf g∣b*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,hgb,hz])
  obtain ⟨c,hc⟩ := dh
  have hcodd : Odd c := by
    by_contra h
    have hce : Even c := Nat.not_odd_iff_even.mp h
    obtain ⟨u,hu⟩ := hce
    rw [hu,mul_add] at hc
    have hb : b=orderOf g*u := by omega
    exact hnz (by rw [← hgb,hb,pow_mul,pow_orderOf_eq_one,one_pow])
  have hpdt : Even (orderOf g*c) := by rw [← hc]; exact even_iff_two_dvd.mpr (dvd_mul_left _ _)
  have hde := (Nat.even_mul.mp hpdt).resolve_right (Nat.not_even_iff_odd.mpr hcodd)
  obtain ⟨k,hk⟩ := hde
  obtain ⟨j,hj⟩ := hcodd
  have hkpos : 0<k := by omega
  have hb : b=k*(2*j+1) := by rw [hk,hj,add_mul] at hc; omega
  have gk : g^k=z := by
    rw [← hgb,hb,show k*(2*j+1)=orderOf g*j+k by rw [hk]; ring,
      pow_add,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  by_cases hj0 : j=0
  · simp [hj0] at hb
    omega
  obtain ⟨s,t,ht,hs⟩ := rep k hkpos gk
  exact False.elim (no_earlier_representation hp hr hp2 hr2 hne hkpos i j (by omega)
    (hb ▸ gap) ht hs)

theorem pell_y_dvd_power (D : ℤ) (f : Solution₁ D) (j : ℕ) : f.y∣(f^j).y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- A candidate whose larger member is a square forces p to divide the
second coordinate of *every* positive solution of the Pell equation for p. -/
theorem upper_square_pell {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime) (hp3 : 3<p)
    (hne : p≠r) (gap : p^(2*i+3)+2=r^(2*j+2))
    {x y : ℤ} (hx : 0<x) (hy : 0<y) (norm : x^2-(p:ℤ)*y^2=1) : (p:ℤ)∣y := by
  let N : ℤ := (p:ℤ)^(2*i+3)
  let Y : ℤ := (p:ℤ)^(i+1)*(r:ℤ)^(j+1)
  have hpz : (3:ℤ)<p := by exact_mod_cast hp3
  have hplus : N+2=(r:ℤ)^(2*j+2) := by dsimp [N]; exact_mod_cast gap
  have hN : N=(p:ℤ)*((p:ℤ)^(i+1))^2 := by
    dsimp [N]; rw [show 2*i+3=(i+1)*2+1 by omega,pow_succ',pow_mul]
  have hfac : N*(N+2)=(p:ℤ)*Y^2 := by
    rw [hplus,hN,show 2*j+2=(j+1)*2 by omega,pow_mul]; dsimp [Y]; ring
  have nn : (N+1)^2-(p:ℤ)*Y^2=1 := by nlinarith only [hfac]
  let f := Solution₁.mk (N+1) Y nn
  have hNpos : 0<N := by dsimp [N]; positivity
  have hrz : (0:ℤ)<r := by exact_mod_cast hr.pos
  have hYpos : 0<Y := by dsimp [Y]; positivity
  have he : Even f.x := by
    have ho : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
    exact (ho.pow (n:=2*i+3)).add_odd (by decide : Odd (1:ℤ))
  have hf := A113609.fundamental_of_neighbors hpz f (show 1<N+1 by omega) hYpos he hp hr hne
    (a:=2*i+3) (b:=2*j+2) (by change N+1-1=N; ring)
    (show N+1+1=(r:ℤ)^(2*j+2) by linarith only [hplus])
  let sol := Solution₁.mk x y norm
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg (show 0<sol.x from hx) (show 0≤sol.y from hy.le)
  have hd : (p:ℤ)∣f.y := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : i+1≠0)) _
  exact hd.trans (show f.y∣sol.y from hn ▸ pell_y_dvd_power _ f n)

end A113609.GeneralGap
