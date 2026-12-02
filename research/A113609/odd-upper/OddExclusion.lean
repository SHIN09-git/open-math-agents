import OddCover
import PrimeSquareProgression
import Mathlib.NumberTheory.LucasPrimality

/-! # A progression excluding all upper exponents inside each previous residue class -/

namespace A113609.OddUpper
open MinusOne

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def marker : ℕ := 151684413632958027135620963313488665776172231
def coreMod : ℕ := fiveMod * (coverMod * marker^2)
private def phi : ℕ := marker * (marker-1)
private def support : List ℕ := [2, 3, 5, 7, 11, 13, 17, 31, 41, 61, 97, 151, 241, 257, 331, 641, 673, 1321, 65537, 6700417]

private theorem support_primes : ∀ l ∈ support, Nat.Prime l := by
  intro l hl
  simp only [support, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_in_product {l : ℕ} (hl : l.Prime) (L : List ℕ)
    (hp : ∀ q ∈ L, Nat.Prime q) (hd : l∣L.prod) : l∈L := by
  induction L with
  | nil => exact False.elim (hl.not_dvd_one (by simpa using hd))
  | cons q qs ih =>
    rcases hl.dvd_mul.mp (by simpa using hd : l∣q*qs.prod) with hq | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl (hp q (by simp))).mp hq))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => hp v (by simp [hv])) ht))

/-- A Lucas certificate with base 3; every prime divisor of marker−1 is in support. -/
theorem marker_prime : marker.Prime := by
  apply lucas_primality marker (3 : ZMod marker)
  · rw [←binPow_eq]; decide +kernel
  · intro l hl hd
    have mem := prime_in_product hl support support_primes (hl.dvd_of_dvd_pow
      (hd.trans (by decide +kernel : marker-1∣support.prod^2)))
    have cert : ∀ e∈support, binPow (3 : ZMod marker) ((marker-1)/e)≠1 := by decide +kernel
    simpa only [binPow_eq] using cert l mem

private theorem support_core {l : ℕ} (hl : l.Prime) (hd : l∣coreMod) : l∈marker::support := by
  have h := hl.dvd_of_dvd_pow (hd.trans (by decide +kernel : coreMod∣(marker*support.prod)^3))
  rcases hl.dvd_mul.mp h with hm | hs
  · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl marker_prime).mp hm))
  · exact List.mem_cons.mpr (Or.inr (prime_in_product hl support support_primes hs))

private theorem marker_checks : ∀ l∈marker::support, l∣phi ∧
    binPow (3 : ZMod (marker^2)) (phi/l)≠1 := by decide +kernel

/-- If the lower base is 1 modulo marker², no prime of the fixed modulus divides b. -/
theorem marker_excludes {p r a b l : ℕ} (hm : p ≡ 1 [MOD marker^2]) (hb : 0<b)
    (gap : p^a+2=r^b) (hl : l.Prime) (hd : l∣coreMod) : ¬l∣b := by
  intro h
  obtain ⟨dv,nt⟩ := marker_checks l (support_core hl hd)
  have h3 : r^b ≡ 3 [MOD marker^2] := by rw [←gap]; simpa using (hm.pow a).add_right 2
  have rc : (r^b).Coprime (marker^2) := h3.gcd_eq.trans (by decide : (3:ℕ).Coprime (marker^2))
  obtain ⟨m,hmul⟩ := h
  have eu := Nat.ModEq.pow_totient ((rc.coprime_dvd_left (dvd_pow_self r hb.ne')).pow_left m)
  have hphi : (marker^2).totient=phi := by
    simpa [phi] using Nat.totient_prime_pow_succ marker_prime 1
  rw [hphi] at eu
  have hprod : b*(phi/l)=m*phi := by
    calc
      _ = m*(l*(phi/l)) := by rw [hmul]; ring
      _ = m*phi := by rw [Nat.mul_div_cancel' dv]
  have hbad : 3^(phi/l) ≡ 1 [MOD marker^2] := calc
    _ ≡ (r^b)^(phi/l) [MOD marker^2] := (h3.pow _).symm
    _ = (r^m)^phi := by rw [←pow_mul,←pow_mul,hprod]
    _ ≡ 1 [MOD marker^2] := eu
  apply nt
  rw [binPow_eq]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbad

private theorem core_residue {v : ℕ} (hv : v.Coprime fiveMod) :
    ∃ x : ℕ, x.Coprime coreMod ∧ ∀ p : ℕ, p ≡ x [MOD coreMod] →
      p ≡ v [MOD fiveMod] ∧ p ≡ coverSeed [MOD coverMod] ∧ p ≡ 1 [MOD marker^2] := by
  obtain ⟨y,hy,hc,hm⟩ := merge_residues (by decide : coverMod.Coprime (marker^2))
    independent_cover.2.1 (by decide : (1:ℕ).Coprime (marker^2))
  obtain ⟨x,hx,hv',hy'⟩ := merge_residues (by decide : fiveMod.Coprime (coverMod*marker^2)) hv hy
  refine ⟨x,hx,?_⟩
  intro p hp
  have ph := (hp.of_dvd (dvd_mul_left (coverMod*marker^2) fiveMod)).trans hy'
  exact ⟨(hp.of_dvd (dvd_mul_right fiveMod (coverMod*marker^2))).trans hv',
    (ph.of_dvd (dvd_mul_right coverMod (marker^2))).trans hc,
    (ph.of_dvd (dvd_mul_left (marker^2) coverMod)).trans hm⟩

/-- Tests for a supplied lower base, with no use of a height or exponent estimate. -/
theorem candidate_constraints {E p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (ha : 2≤a) (hb : 2≤b)
    (pw : p ≡ oldMod-1 [MOD oldMod]) (pcover : p ≡ coverSeed [MOD coverMod])
    (pm : p ≡ 1 [MOD marker^2])
    (localSq : ∀ l : ℕ, l.Prime → l≤E → ¬l∣coreMod → p ≡ l-1 [MOD l^2])
    (gap : p^a+2=r^b) : Odd b ∧ (3∣a ∨ 5∣a) ∧ ∀ l : ℕ, l.Prime → l∣b → E<l := by
  have nb := marker_excludes pm (by omega : 0<b) gap Nat.prime_two (by decide : 2∣coreMod)
  have ob := Nat.not_even_iff_odd.mp (fun ev => nb (even_iff_two_dvd.mp ev))
  have oa := ClassPell.large_gap_odd_lower hp hr (large_of_old pw) ha hb gap
  refine ⟨ob,three_or_five hp hr pw pcover ha hb ob gap,?_⟩
  intro l hl hdb
  by_contra! small
  by_cases orig : l∣coreMod
  · exact marker_excludes pm (by omega) gap hl orig hdb
  · have ol := hl.odd_of_ne_two (fun eq => nb (eq ▸ hdb))
    exact not_upper_of_square_residue hp.pos hr.one_lt oa (by omega) hl ol
      (localSq l hl small orig) gap hdb

/-- For any numerical cutoff E this is unconditional, including the CRT construction.
All prime factors of any upper exponent would have to exceed E. -/
theorem sieve_each_class (E : ℕ) {v : ℕ} (hv : v.Coprime fiveMod) (hw : v ≡ oldMod-1 [MOD oldMod]) :
    ∃ c : ℕ, c.Coprime (progressionMod coreMod E) ∧ ∀ p : ℕ, p ≡ c [MOD progressionMod coreMod E] →
      p ≡ v [MOD fiveMod] ∧ p ≡ coverSeed [MOD coverMod] ∧
      ∀ r a b : ℕ, p.Prime → r.Prime → 2≤a → 2≤b → p^a+2=r^b →
        Odd b ∧ (3∣a ∨ 5∣a) ∧ ∀ l : ℕ, l.Prime → l∣b → E<l := by
  obtain ⟨x,hx,core⟩ := core_residue hv
  obtain ⟨c,hc,sieve⟩ := refine_by_squares hx E
  refine ⟨c,hc,?_⟩
  intro p pc
  obtain ⟨px,localSq⟩ := sieve p pc
  obtain ⟨pv,pcover,pm⟩ := core p px
  have pw := (pv.of_dvd (by decide : oldMod∣fiveMod)).trans hw
  refine ⟨pv,pcover,?_⟩
  intro r a b hp hr ha hb gap
  exact candidate_constraints hp hr ha hb pw pcover pm localSq gap

def finalMod : ℕ := progressionMod coreMod (exponentLimit 5)

/-- An entire reduced progression inside each admissible old class. The only
external premise is the published exponent bound for the two fixed polynomials. -/
theorem excluded_each_class (paper : PaperExponentBounds) {v : ℕ} (hv : v.Coprime fiveMod)
    (hw : v ≡ oldMod-1 [MOD oldMod]) :
    ∃ c : ℕ, c.Coprime finalMod ∧ ∀ p : ℕ, p ≡ c [MOD finalMod] →
      p ≡ v [MOD fiveMod] ∧ ∀ r a b : ℕ, p.Prime → r.Prime → 2≤a → 2≤b → p^a+2≠r^b := by
  obtain ⟨c,hc,cert⟩ := sieve_each_class (exponentLimit 5) hv hw
  refine ⟨c,hc,?_⟩
  intro p pc
  obtain ⟨pv,pcover,test⟩ := cert p pc
  refine ⟨pv,?_⟩
  intro r a b hp hr ha hb gap
  obtain ⟨ob,_,rough⟩ := test r a b hp hr ha hb gap
  have pw := (pv.of_dvd (by decide : oldMod∣fiveMod)).trans hw
  have bound := bounded_upper paper hp hr pw pcover ha hb ob gap
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  exact (Nat.not_lt_of_ge ((Nat.le_of_dvd (by omega : 0<b) hd).trans bound)) (rough l hl hd)

theorem unbounded_each_class (paper : PaperExponentBounds) {v : ℕ} (hv : v.Coprime fiveMod)
    (hw : v ≡ oldMod-1 [MOD oldMod]) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ v [MOD fiveMod] ∧
      ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2≠r^b := by
  obtain ⟨c,hc,good⟩ := excluded_each_class paper hv hw
  have hm : 0<finalMod := progression_pos (by decide : 0<coreMod)
  obtain ⟨p,hpB,hp,pc⟩ := Nat.forall_exists_prime_gt_and_modEq B hm.ne' hc
  obtain ⟨pv,test⟩ := good p pc
  exact ⟨p,hpB,hp,pv,fun r a b hr => test r a b hp hr⟩

/-- All reduced tuples of residues at 7, 13, 241, 97 and 673 are allowed. -/
theorem unbounded_old_tuple (paper : PaperExponentBounds) {u : ℕ} (hu : u.Coprime aux) (B : ℕ) :
    ∃ p>B, p.Prime ∧ p ≡ oldMod-1 [MOD oldMod] ∧ p ≡ u [MOD aux] ∧
      ∀ r a b : ℕ, r.Prime → 2≤a → 2≤b → p^a+2≠r^b := by
  obtain ⟨v,hv,vw,vu⟩ := merge_residues (by decide : oldMod.Coprime aux)
    (by decide : (oldMod-1).Coprime oldMod) hu
  obtain ⟨p,hpB,hp,pv,good⟩ := unbounded_each_class paper hv vw B
  exact ⟨p,hpB,hp,(pv.of_dvd (by decide : oldMod∣fiveMod)).trans vw,
    (pv.of_dvd (by decide : aux∣fiveMod)).trans vu,good⟩

theorem old_tuple_count : aux.totient=1114767360 := by
  rw [show aux=7*13*241*97*673 by decide,
    Nat.totient_mul (by decide : ((7:ℕ)*13*241*97).Coprime 673),
    Nat.totient_mul (by decide : ((7:ℕ)*13*241).Coprime 97),
    Nat.totient_mul (by decide : ((7:ℕ)*13).Coprime 241),
    Nat.totient_mul (by decide : (7:ℕ).Coprime 13),
    Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_prime (by norm_num : Nat.Prime 241), Nat.totient_prime (by norm_num : Nat.Prime 97),
    Nat.totient_prime (by norm_num : Nat.Prime 673)]

end A113609.OddUpper
