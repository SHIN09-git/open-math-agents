import PrimeCover
import Mathlib.FieldTheory.Finite.Basic

/-! # A progression inside p = −1 modulo 8(2^64 − 1) -/

namespace A113609.MinusOne
open ClassPell

def oldMod : ℕ := 8 * modulus
def aux : ℕ := 7 * 13 * 241 * 97 * 673
def fiveMod : ℕ := oldMod * aux
def step : ℕ := fiveMod * 19
def seed : ℕ := 2235873224458430282055806944319

/-- The rational prime forced by one of the five exponent congruences. -/
private def forced (j : ℕ) : ℕ :=
  if j % 6 = 1 then 7 else if j % 12 = 5 then 13 else if j % 24 = 11 then 241
  else if j % 48 = 23 then 97 else 673

private theorem forced_prime (j : ℕ) : (forced j).Prime := by
  unfold forced
  repeat' split
  all_goals norm_num

private theorem covered : ∀ j : Fin 48, j.val % 2 = 1 → j.val % 3 ≠ 0 →
    forced j.val ∣ aux ∧ (seed ^ j.val + 2) % forced j.val = 0 ∧
    forced j.val % 17 ≠ 1 := by decide +kernel

/-- An odd root of unity in the group of 16 nonzero residues is 1. -/
theorem upper_mod17 {r b : ℕ} (hb : Odd b) (h : r^b ≡ 1 [MOD 17]) : r % 17 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hz : (r : ZMod 17)^b = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  have nz : (r : ZMod 17) ≠ 0 := by
    intro h0
    rw [h0,zero_pow hb.pos.ne'] at hz
    exact zero_ne_one hz
  have h16 : (r : ZMod 17)^16 = 1 := ZMod.pow_card_sub_one_eq_one nz
  have db := orderOf_dvd_of_pow_eq_one hz
  have d16 := orderOf_dvd_of_pow_eq_one h16
  have hc : b.Coprime 16 := (Nat.coprime_two_right.mpr hb).pow_right 4
  have d := Nat.dvd_gcd db d16
  rw [hc.gcd_eq_one] at d
  have one := orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
  exact (ZMod.natCast_eq_natCast_iff r 1 17).1 (by simpa using one)

/-- An even upper power is impossible as soon as p is 1 modulo 19. -/
theorem no_even_upper {p r a b : ℕ} (hp : p ≡ 1 [MOD 19]) (hb : Even b) :
    p^a + 2 ≠ r^b := by
  intro gap
  obtain ⟨k,hk⟩ := hb
  have hs : (r^k)^2 ≡ 3 [MOD 19] := by
    rw [← pow_mul, show k*2=b by omega, ← gap]
    simpa using (hp.pow a).add_right 2
  let j : Fin 19 := ⟨r^k % 19,Nat.mod_lt _ (by decide)⟩
  have no : ∀ u : Fin 19, ¬u.val^2 ≡ 3 [MOD 19] := by decide +kernel
  exact no j (((Nat.mod_modEq _ _).pow 2).trans hs)

/-- The same modulus tests the candidate first coordinate of the minimum
Pell point; in fact it rules it out for every point with natural coordinates. -/
theorem pell_mod19 {p x y : ℕ} (hp : p ≡ 1 [MOD 19]) (hn : x^2 = 1 + p*y^2) :
    ¬ x ≡ 2 [MOD 19] := by
  intro hx
  have h : (1+p*y^2) ≡ 4 [MOD 19] := hn ▸ hx.pow 2
  have h' : (1+y^2) ≡ 4 [MOD 19] :=
    (by simpa using ((hp.mul_right (y^2)).add_left 1).symm : 1+y^2 ≡ 1+p*y^2 [MOD 19]).trans h
  let j : Fin 19 := ⟨y%19,Nat.mod_lt _ (by decide)⟩
  have check : ∀ u : Fin 19, ¬(1+u.val^2) ≡ 4 [MOD 19] := by decide +kernel
  exact check j ((((Nat.mod_modEq y 19).pow 2).add_left 1).trans h')

theorem seed_data : seed.Coprime step ∧ seed ≡ oldMod-1 [MOD oldMod] ∧
    seed ≡ 1 [MOD 19] ∧ seed ≡ 16 [MOD 17] := by decide +kernel

/-- The five congruences alone force the cubic reduction for odd upper exponents. -/
theorem odd_cube_reduction {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hlarge : 25<p)
    (hm : p ≡ seed [MOD fiveMod]) (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (gap : p^a+2=r^b) :
    3 ∣ a ∧ Odd b ∧ 5 ≤ b := by
  have oa := ClassPell.large_gap_odd_lower hp hr hlarge ha hb gap
  have p17 := (hm.of_dvd (by decide : 17∣fiveMod)).trans seed_data.2.2.2
  have a2 : a%2=1 := by obtain ⟨k,hk⟩ := oa; omega
  have per := ClassPell.reduce_exponent (x:=16) (d:=2) (m:=17) (by decide) a
  rw [a2,pow_one] at per
  have r17 := upper_mod17 ob (gap ▸ (((p17.pow a).trans per).add_right 2).trans
    (by decide : 16+2 ≡ 1 [MOD 17]))
  have div3 : 3∣a := by
    by_contra hn
    let j : Fin 48 := ⟨a%48, Nat.mod_lt _ (by decide)⟩
    have ja2 : j.val%2=1 := by change (a%48)%2=1; omega
    have ja3 : j.val%3≠0 := by change (a%48)%3≠0; omega
    obtain ⟨dq,hq,neq⟩ := covered j ja2 ja3
    have h48 : seed^48 ≡ 1 [MOD aux] := by decide +kernel
    have hpa := ((hm.of_dvd (by decide : aux∣fiveMod)).pow a).trans (ClassPell.reduce_exponent h48 a)
    have dgap : forced j.val ∣ p^a+2 := Nat.modEq_zero_iff_dvd.mp
      (((hpa.of_dvd dq).add_right 2).trans (show seed^j.val+2 ≡ 0 [MOD forced j.val] from hq))
    have eq := (Nat.prime_dvd_prime_iff_eq (forced_prime j.val) hr).mp
      ((forced_prime j.val).dvd_of_dvd_pow (gap ▸ dgap))
    exact neq (eq ▸ r17)
  have cop := GeneralGap.exponents_coprime hp.pos (by omega : 0<a) gap
  have nb3 : b≠3 := by
    rintro rfl
    have d := Nat.dvd_gcd div3 (dvd_refl 3)
    rw [cop.gcd_eq_one] at d
    omega
  exact ⟨div3, ob, by obtain ⟨k,hk⟩ := ob; omega⟩

/-- Every putative solution in this progression has a divisible by 3
and b odd and at least 5. Neither exponent is bounded in this reduction. -/
theorem cube_reduction {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hlarge : 25<p)
    (hm : p ≡ seed [MOD step]) (ha : 2≤a) (hb : 2≤b) (gap : p^a+2=r^b) :
    3 ∣ a ∧ Odd b ∧ 5 ≤ b := by
  have h19 := (hm.of_dvd (by decide : 19∣step)).trans seed_data.2.2.1
  have ob : Odd b := Nat.not_even_iff_odd.mp (fun he => no_even_upper h19 he gap)
  exact odd_cube_reduction hp hr hlarge (hm.of_dvd (by decide : fiveMod ∣ step)) ha hb ob gap

/-- A class in the old missing progression whose only possible exceptions
come from the single polynomial X^3+2. -/
theorem unbounded_reduction (B : ℕ) : ∃ p > max B 100000, p.Prime ∧
    p ≡ oldMod-1 [MOD oldMod] ∧ p ≡ seed [MOD step] ∧
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2=r^b → 3∣a ∧ Odd b ∧ 5≤b := by
  obtain ⟨p,hB,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 100000)
    (by decide : step≠0) seed_data.1
  have hW := (hm.of_dvd (by decide : oldMod∣step)).trans seed_data.2.1
  exact ⟨p,hB,hp,hW,hm,fun _ _ _ hr ha hb => cube_reduction hp hr (by omega) hm ha hb⟩

/-- The exact specialization of the published superelliptic bounds used
below. It is a hypothesis of the next two theorems, never an axiom. -/
def CubicBound (C : ℕ) : Prop :=
  ∀ X Y b : ℕ, 1 < Y → 5 ≤ b → Odd b → X^3+2=Y^b → X ≤ C

theorem no_gap_above {C p : ℕ} (bound : CubicBound C) (hp : p.Prime)
    (hlarge : max C 25 < p) (hm : p ≡ seed [MOD step]) :
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2 ≠ r^b := by
  intro r a b hr ha hb gap
  obtain ⟨⟨k,hk⟩,ob,h5⟩ := cube_reduction hp hr (by omega) hm ha hb gap
  have xle := bound (p^k) r b hr.one_lt h5 ob (by simpa [hk,pow_mul, Nat.mul_comm 3 k] using gap)
  have lo : p ≤ p^k := Nat.le_pow (by omega : 0<k)
  omega

theorem unbounded_excluded_of_cubic_bound {C : ℕ} (bound : CubicBound C) (B : ℕ) :
    ∃ p > max B 100000, p.Prime ∧ p ≡ oldMod-1 [MOD oldMod] ∧ p ≡ seed [MOD step] ∧
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2 ≠ r^b := by
  obtain ⟨p,hl,hp,hw,hm,_⟩ := unbounded_reduction (max B C)
  exact ⟨p,by omega,hp,hw,hm,no_gap_above bound hp (by omega) hm⟩

/-- Numerical bounds obtained by specializing Theorems 2.3 and 2.1 of
Bérczes, Evertse and Győry to X³+2, respectively. -/
def exponentBound : ℕ := 90^120 * 2^33
def heightBound (b : ℕ) : ℕ := 18^(378*b^3) * 2^(216*b^2)
def cutoff (E : ℕ) : ℕ := 3 ^ heightBound E

/-- Round a logarithmic upper bound to a single integer cutoff. -/
theorem le_cutoff_of_log {X m E : ℕ} (hle : m≤E)
    (hlog : Real.log X ≤ (heightBound m : ℝ)) : X ≤ cutoff E := by
  have hm : heightBound m ≤ heightBound E := by
    unfold heightBound
    gcongr <;> norm_num
  by_cases hx : X=0
  · rw [hx]; exact Nat.zero_le _
  have hpos : 0<(X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at hexp
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hround : Real.exp (heightBound m : ℝ) ≤ (3 : ℝ)^(heightBound m) := by
    simpa only [mul_one, Real.exp_nat_mul] using
      (show Real.exp ((heightBound m : ℝ)*1) ≤ (3 : ℝ)^(heightBound m) by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he _)
  have hn : X ≤ 3^(heightBound m) := by exact_mod_cast hexp.trans hround
  exact hn.trans (Nat.pow_le_pow_right (by decide) hm)

/-- Only the two published numerical inequalities are inputs. The integer
rounding and uniformity in b are checked in Lean. -/
private theorem round_paper_bounds (E : ℕ)
    (paper : ∀ X Y b : ℕ, 1<Y → 5≤b → Odd b → X^3+2=Y^b →
      b≤E ∧ Real.log X ≤ (heightBound b : ℝ)) : CubicBound (cutoff E) := by
  intro X Y b hy hb ob eq
  obtain ⟨hle,hlog⟩ := paper X Y b hy hb ob eq
  exact le_cutoff_of_log hle hlog

theorem cubic_bound_of_published_inequalities
    (paper : ∀ X Y b : ℕ, 1<Y → 5≤b → Odd b → X^3+2=Y^b →
      b≤exponentBound ∧ Real.log X ≤ (heightBound b : ℝ)) : CubicBound (cutoff exponentBound) :=
  round_paper_bounds exponentBound paper

/-- The full progression and its six extra residues. -/
theorem progression_data : step=4014288153898888612134747548280 ∧
    seed%7=5 ∧ seed%13=7 ∧ seed%241=121 ∧ seed%97=49 ∧ seed%673=336 ∧ seed%19=1 := by
  decide +kernel

/-- Apply the two stated inequalities of Bérczes, Evertse and Győry to
obtain arbitrarily large excluded primes in the requested progression. -/
theorem unbounded_excluded_of_published_inequalities
    (paper : ∀ X Y b : ℕ, 1<Y → 5≤b → Odd b → X^3+2=Y^b →
      b≤exponentBound ∧ Real.log X ≤ (heightBound b : ℝ)) (B : ℕ) :
    ∃ p > max B 100000, p.Prime ∧ p ≡ oldMod-1 [MOD oldMod] ∧ p ≡ seed [MOD step] ∧
    ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2 ≠ r^b :=
  unbounded_excluded_of_cubic_bound (cubic_bound_of_published_inequalities paper) B

end A113609.MinusOne
