import LowerSquare
import FormalConjectures.OEIS.«113609»
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Reduction of the actual A113609 target and the scope of fixed-modulus sieves -/
namespace A113609.GeneralGap

/-- Distinct positive d-th powers with d at least two cannot differ by 2. -/
theorem no_equal_exponent {u v d : ℕ} (hu : 0<u) (hd : 2≤d) : u^d+2≠v^d := by
  intro h
  have huv : u<v := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn d
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  have hs : u^2+3≤v^2 := by
    have hh := Nat.pow_le_pow_left (show u+1≤v by omega) 2
    nlinarith
  have hp := Nat.mul_le_mul hs (Nat.pow_le_pow_left huv.le k)
  have hpos : 0<u^k := by positivity
  rw [hk,pow_add,pow_add] at h
  nlinarith only [h,hp,hpos]

theorem exponents_coprime {p r a b : ℕ} (hp : 0<p) (ha : 0<a) (h : p^a+2=r^b) :
    a.Coprime b := by
  change a.gcd b=1
  by_contra hn
  let d := a.gcd b
  have hd : 2≤d := by have := Nat.gcd_pos_of_pos_left b ha; dsimp [d]; omega
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right a b
  apply no_equal_exponent (u:=p^u) (v:=r^v) (d:=d) (by positivity) hd
  simpa only [hu,hv,Nat.mul_comm d u,Nat.mul_comm d v,pow_mul] using
    (show p^(d*u)+2=r^(d*v) from by rwa [←hu,←hv])

private theorem classify_bases {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (ha : 2≤a)
    (hb : 2≤b) (gap : p^a+2=r^b) : 2<p ∧ 2<r ∧ p≠r := by
  have hpa := dvd_pow_self p (by omega : a≠0)
  have hra := dvd_pow_self r (by omega : b≠0)
  have heq : (2∣p) ↔ (2∣r) := by
    constructor
    · intro h
      apply Nat.prime_two.dvd_of_dvd_pow (n:=b)
      rw [←gap]; exact dvd_add (h.trans hpa) dvd_rfl
    · intro h
      apply Nat.prime_two.dvd_of_dvd_pow (n:=a)
      have hd : 2∣p^a+2 := gap ▸ h.trans hra
      omega
  have hpodd : ¬2∣p := by
    intro hd
    have hp4 : 4∣p^a := pow_dvd_pow_of_dvd_of_le hd ha
    have hr4 : 4∣r^b := pow_dvd_pow_of_dvd_of_le (heq.mp hd) hb
    omega
  have hp2 : 2<p := by have := hp.two_le; omega
  have hrodd : ¬2∣r := fun hd => hpodd (heq.mpr hd)
  have hr2 : 2<r := by have := hr.two_le; omega
  refine ⟨hp2,hr2,?_⟩
  rintro rfl
  have hd : p∣2 := (Nat.dvd_add_right hpa).mp (gap ▸ hra)
  exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)

/-- Equivalent to the official existential, without using that conjecture as a premise. -/
theorem target_iff_odd_lower :
    (∃ N ≥ 1000000, OeisA113609.IsOeisPrimePower N ∧ OeisA113609.IsOeisPrimePower (N+2) ∧
      ¬N.Prime ∧ ¬(N+2).Prime) ↔
    ∃ p r a b : ℕ, p.Prime ∧ r.Prime ∧ 2<p ∧ 2<r ∧ p≠r ∧ 3≤a ∧ Odd a ∧
      2≤b ∧ a.Coprime b ∧ 1000000≤p^a ∧ p^a+2=r^b := by
  constructor
  · rintro ⟨N,hbound,hN,hR,hnp,hnr⟩
    obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff _).1 (hN.resolve_left (by omega))
    obtain ⟨r,b,hr,hb,hrb⟩ := (isPrimePow_nat_iff _).1 (hR.resolve_left (by omega))
    have ha2 : 2≤a := by
      by_contra! h
      have ha1 : a=1 := by omega
      rw [ha1,pow_one] at hpa
      exact hnp (hpa ▸ hp)
    have hb2 : 2≤b := by
      by_contra! h
      have hb1 : b=1 := by omega
      rw [hb1,pow_one] at hrb
      exact hnr (hrb ▸ hr)
    have gap : p^a+2=r^b := by rw [hpa,hrb]
    obtain ⟨hp2,hr2,hne⟩ := classify_bases hp hr ha2 hb2 gap
    have hcop := exponents_coprime hp.pos ha gap
    have hoa : Odd a := by
      by_contra h
      obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp h
      have hob : Odd b := by
        by_contra hn
        have htwo : 2∣a.gcd b := Nat.dvd_gcd (even_iff_two_dvd.mp ⟨u,hu⟩)
          (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))
        rw [hcop.gcd_eq_one] at htwo
        exact (by decide : ¬2∣1) htwo
      obtain ⟨v,hv⟩ := hob
      have hA : a=2*(u-1+1) := by omega
      have hB : b=2*(v-1)+3 := by omega
      have h25 := lower_square hp hr hp2 hr2 hne (hA ▸ hB ▸ gap)
      rw [←hA,hpa] at h25
      omega
    refine ⟨p,r,a,b,hp,hr,hp2,hr2,hne,?_,hoa,hb2,hcop,by omega,gap⟩
    obtain ⟨u,hu⟩ := hoa
    omega
  · rintro ⟨p,r,a,b,hp,hr,_,_,_,ha,_,hb,_,hbound,gap⟩
    refine ⟨p^a,hbound,Or.inr ((isPrimePow_nat_iff _).2 ⟨p,a,hp,by omega,rfl⟩),?_,
      Nat.Prime.not_prime_pow (by omega),?_⟩
    · rw [gap]; exact Or.inr ((isPrimePow_nat_iff _).2 ⟨r,b,hr,by omega,rfl⟩)
    · rw [gap]; exact Nat.Prime.not_prime_pow hb

/-- Once the branch with a base equal to 3 is classified, an entire residue
class of lower primes is excluded, independently of their size. -/
theorem lower_mod_three {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : p≠3) (hr3 : r≠3) (gap : p^a+2=r^b) : p%3=2 := by
  have not_dvd {u : ℕ} (hu : u.Prime) (hn : u≠3) : ¬3∣u :=
    fun d => hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hu).1 d).symm
  have pm := not_dvd hp hp3
  by_contra hn
  have h1 : p ≡ 1 [MOD 3] := by change p%3=1; omega
  have hpow := h1.pow a
  simp only [one_pow] at hpow
  change p^a%3=1 at hpow
  have hd : 3∣r^b := by omega
  exact not_dvd hr hr3 (Nat.prime_three.dvd_of_dvd_pow hd)

theorem odd_upper_mod_three {p r a b : ℕ} (hp : p%3=2) (ha : Odd a) (hb : Odd b)
    (gap : p^a+2=r^b) : r%3=1 := by
  have odd_power (u n : ℕ) (hn : Odd n) : u^n ≡ u [MOD 3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    have cases : ∀ t : ZMod 3, t=0 ∨ t=1 ∨ t= -1 := by decide
    obtain h|h|h := cases u
    · have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
      rw [h,zero_pow hn0]
    · rw [h,one_pow]
    · rw [h,hn.neg_one_pow]
  have h₁ := odd_power p a ha
  have h₂ := odd_power r b hb
  change p^a%3=p%3 at h₁
  change r^b%3=r%3 at h₂
  omega

theorem upper_square_mod_twenty_four {p r a b : ℕ} (hp : Odd p) (hr : Odd r)
    (ha : Odd a) (hb : Even b) (h3 : p%3=2) (gap : p^a+2=r^b) : p%24=23 := by
  have sq (u : ℕ) (hu : Odd u) : (u : ZMod 8)^2=1 := by
    obtain ⟨k,hk⟩ := hu
    rw [show u=2*k+1 by omega]
    push_cast
    exact (by decide : ∀ t : ZMod 8, (2*t+1)^2=1) _
  have hg := congrArg (fun n : ℕ => (n : ZMod 8)) gap
  push_cast at hg
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rw [show a=2*i+1 by omega,show b=2*j by omega,pow_succ,pow_mul,pow_mul,
    sq p hp,sq r hr,one_pow,one_pow,one_mul] at hg
  have hp7 : (p : ZMod 8)=(7:ℕ) := by
    exact (by decide : ∀ t : ZMod 8, t+2=1 → t=(7:ℕ)) _ hg
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).1 hp7
  change p%8=7 at he
  omega

/-- The three exponent pairs in the modular search exhaust unequal odd
primes below 11, up to exchanging the exponents. -/
theorem small_signatures {e f : ℕ} (he : e.Prime) (hf : f.Prime) (hf2 : 2<f) (hfe : f<e) :
    (e=5 ∧ f=3) ∨ (e=7 ∧ f=3) ∨ (e=7 ∧ f=5) ∨ 11≤e := by
  by_cases h : 11≤e
  · exact Or.inr (Or.inr (Or.inr h))
  have low : 4≤e := by omega
  have top : e≤10 := by omega
  interval_cases e <;> interval_cases f <;> norm_num at *

/-- Every fixed modulus admits arbitrarily large distinct prime bases
passing the gap congruence, for any odd lower exponent and any upper exponent. -/
theorem local_survivors {M : ℕ} (hM : M≠0) (B a b : ℕ) (ha : Odd a) :
    ∃ p>B, ∃ r>p, p.Prime ∧ r.Prime ∧ p^a+2 ≡ r^b [MOD M] := by
  have hc : (M-1).Coprime M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
    simp
  obtain ⟨p,hp,pp,pe⟩ := Nat.forall_exists_prime_gt_and_modEq B hM hc
  obtain ⟨r,hr,pr,re⟩ := Nat.forall_exists_prime_gt_and_modEq p hM (Nat.coprime_one_left M)
  have minus : ((M-1 : ℕ):ZMod M) = -1 := by
    have hh := congrArg (fun n : ℕ => (n:ZMod M)) (show M-1+1=M by omega)
    push_cast only [Nat.cast_add,Nat.cast_one] at hh
    rw [ZMod.natCast_self] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hpz := ((ZMod.natCast_eq_natCast_iff _ _ _).2 pe).trans minus
  have hrz : (r:ZMod M)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 re
  refine ⟨p,hp,r,hr,pp,pr,(ZMod.natCast_eq_natCast_iff _ _ _).1 ?_⟩
  push_cast
  rw [hpz,hrz,ha.neg_one_pow,one_pow]
  ring

end A113609.GeneralGap
