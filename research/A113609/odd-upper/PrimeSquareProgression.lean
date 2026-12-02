import AdaptivePell
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Reduced progressions with prescribed prime-square valuations -/

namespace A113609.OddUpper

theorem merge_residues {m n u v : ℕ} (hmn : m.Coprime n)
    (hu : u.Coprime m) (hv : v.Coprime n) :
    ∃ x : ℕ, x.Coprime (m*n) ∧ x ≡ u [MOD m] ∧ x ≡ v [MOD n] := by
  let c := Nat.chineseRemainder hmn u v
  exact ⟨c, Nat.coprime_mul_iff_right.mpr ⟨c.prop.1.gcd_eq.trans hu, c.prop.2.gcd_eq.trans hv⟩,
    c.prop.1, c.prop.2⟩

def additionalPrimes (n E : ℕ) : Finset ℕ :=
  (Finset.range (E+1)).filter (fun l => l.Prime ∧ ¬l∣n)

def progressionMod (n E : ℕ) : ℕ := n * ∏ l ∈ additionalPrimes n E, l^2

private theorem mem_additional {l n E : ℕ} :
    l ∈ additionalPrimes n E ↔ l≤E ∧ l.Prime ∧ ¬l∣n := by
  simp [additionalPrimes]

theorem progression_pos {n E : ℕ} (hn : 0<n) : 0<progressionMod n E :=
  Nat.mul_pos hn (Finset.prod_pos fun _ hl => pow_pos (mem_additional.mp hl).2.1.pos 2)

/-- Refine any reduced residue by p = ell−1 modulo ell² at every fresh prime
up to E. The formula does not enumerate the primes when E is symbolic. -/
theorem refine_by_squares {n u : ℕ} (hu : u.Coprime n) (E : ℕ) :
    ∃ x : ℕ, x.Coprime (progressionMod n E) ∧
      ∀ p : ℕ, p ≡ x [MOD progressionMod n E] → p ≡ u [MOD n] ∧
      ∀ l : ℕ, l.Prime → l≤E → ¬l∣n → p ≡ l-1 [MOD l^2] := by
  let S := additionalPrimes n E
  let V := ∏ l ∈ S, l^2
  have mem {l : ℕ} (hl : l∈S) := (mem_additional.mp hl).2
  let v := Nat.chineseRemainderOfFinset (fun l : ℕ => l-1) (fun l => l^2) S
    (fun l hl => pow_ne_zero 2 (mem hl).1.ne_zero)
    (fun l hl q hq hne => (((Nat.coprime_primes (mem hl).1 (mem hq).1).mpr hne).pow_left 2).pow_right 2)
  have nc : n.Coprime V := Nat.coprime_prod_right_iff.mpr (fun _ hl =>
    (((mem hl).1.coprime_iff_not_dvd.mpr (mem hl).2).symm.pow_right 2))
  have vc : v.val.Coprime V := by
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    have prime := (mem hl).1
    have positive := prime.one_lt
    have non : ¬l∣l-1 := fun h => by have := Nat.le_of_dvd (by omega : 0<l-1) h; omega
    exact (v.prop l hl).gcd_eq.trans ((prime.coprime_iff_not_dvd.mpr non).symm.pow_right 2)
  obtain ⟨x,hx,xn,xv⟩ := merge_residues nc hu vc
  refine ⟨x,hx,?_⟩
  intro p hp
  have pn := (hp.of_dvd (dvd_mul_right n V)).trans xn
  have pv := (hp.of_dvd (dvd_mul_left V n)).trans xv
  refine ⟨pn,?_⟩
  intro l hl hE hn
  have hs : l∈S := mem_additional.mpr ⟨hE,hl,hn⟩
  exact (pv.of_dvd (Finset.dvd_prod_of_mem (fun i : ℕ => i^2) hs)).trans (v.prop l hs)

theorem not_upper_of_square_residue {p r a b l : ℕ} (hp : 0<p) (hr : 1<r)
    (ha : Odd a) (hb : 0<b) (hl : l.Prime) (ol : Odd l) (hm : p ≡ l-1 [MOD l^2])
    (gap : p^a+2=r^b) : ¬l∣b := by
  intro hd
  have hpos := hl.pos
  have h : p+1 ≡ l [MOD l^2] := by simpa [Nat.sub_add_cancel hpos] using hm.add_right 1
  have dx : l∣p+1 := (h.dvd_iff (dvd_pow_self l (by decide : 2≠0))).mpr (dvd_refl _)
  have bad := (h.dvd_iff (dvd_refl (l^2))).mp (MinusOne.prime_square_of_upper hp hr ha hb hl ol hd dx gap)
  have bound := Nat.le_of_dvd hl.pos bad
  nlinarith only [bound, hl.one_lt, Nat.mul_le_mul_left l hl.two_le]

end A113609.OddUpper
