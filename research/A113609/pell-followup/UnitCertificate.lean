import PellCandidates
import Mathlib.FieldTheory.Finite.Basic

/-! An elementary certificate of minimality for a (possibly very large) Pell unit.
A modular image of a proper power must be a proper power in every residue field. -/

namespace A113609.Followup

open Pell

structure PowerTest where
  exponent : ℕ
  modulus : ℕ
  root : ℕ
  deriving DecidableEq, Repr

/-- Reduction of x+y√D after choosing an image of √D modulo m. -/
private def imageMod {D : ℤ} {m : ℕ} (t : ZMod m) (z : Solution₁ D) : ZMod m :=
  (z.x : ZMod m) + t * (z.y : ZMod m)

private theorem image_mul {D : ℤ} {m : ℕ} {t : ZMod m} (ht : t^2 = (D : ZMod m))
    (a b : Solution₁ D) : imageMod t (a*b) = imageMod t a * imageMod t b := by
  simp only [imageMod, Solution₁.x_mul, Solution₁.y_mul, Int.cast_add, Int.cast_mul]
  linear_combination -(a.y : ZMod m) * (b.y : ZMod m) * ht

private theorem image_pow {D : ℤ} {m : ℕ} {t : ZMod m} (ht : t^2 = (D : ZMod m))
    (a : Solution₁ D) (n : ℕ) : imageMod t (a^n) = imageMod t a ^ n := by
  induction n with
  | zero => simp [imageMod]
  | succ k ih => rw [pow_succ, image_mul ht, ih, pow_succ]

private theorem bin_eq_pow {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

def PowerTest.Valid (D X Y : ℤ) (c : PowerTest) : Prop :=
  c.modulus.Prime ∧ c.exponent ∣ c.modulus-1 ∧
  (c.root : ZMod c.modulus)^2 = (D : ZMod c.modulus) ∧
  npowBinRec ((c.modulus-1)/c.exponent)
    ((X : ZMod c.modulus) + (c.root : ZMod c.modulus) * (Y : ZMod c.modulus)) ≠ 1

instance (D X Y : ℤ) (c : PowerTest) : Decidable (c.Valid D X Y) := by
  unfold PowerTest.Valid
  infer_instance

private theorem not_power {D : ℤ} {s : Solution₁ D} {c : PowerTest}
    (ok : c.Valid D s.x s.y) (z : Solution₁ D) : s ≠ z^c.exponent := by
  obtain ⟨hm, hd, ht, htest⟩ := ok
  let _ : Fact c.modulus.Prime := ⟨hm⟩
  let t : ZMod c.modulus := c.root
  have ha : imageMod t z ≠ 0 := by
    have hu : (1 : ZMod c.modulus) = imageMod t z * imageMod t z⁻¹ := by
      rw [← image_mul ht, mul_inv_cancel]
      simp [imageMod]
    intro hz
    rw [hz, zero_mul] at hu
    exact one_ne_zero hu
  intro he
  change npowBinRec _ (imageMod t s) ≠ 1 at htest
  apply htest
  rw [he, image_pow ht, bin_eq_pow, ← pow_mul, Nat.mul_div_cancel' hd]
  exact ZMod.pow_card_sub_one_eq_one ha

private theorem x_pow_lower {D : ℤ} {f : Solution₁ D} (hD : 0 ≤ D)
    (hx : 0 < f.x) (hy : 0 < f.y) (n : ℕ) : f.x^n ≤ (f^n).x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (f^n).y := by
      cases n with
      | zero => simp
      | succ k => exact (Solution₁.y_pow_succ_pos hx hy k).le
    rw [pow_succ, pow_succ, Solution₁.x_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ih hx.le)
      (mul_nonneg hD (mul_nonneg hn hy.le))

/-- If a positive solution has height < b^B with b² ≤ D, any proper power
index has a prime divisor r<B. The supplied modular tests rule out all of them. -/
theorem fundamental_by_power_tests {D : ℤ} (s : Solution₁ D) (hx : 1 < s.x)
    (hy : 0 < s.y) {b : ℤ} {B : ℕ} (hb : 1 < b) (hD : b^2 ≤ D)
    (hheight : s.x < b^B) (tests : List PowerTest)
    (hvalid : tests.all (fun c => decide (c.Valid D s.x s.y)) = true)
    (hcover : ∀ r : Fin B, r.val.Prime → tests.any (fun c => c.exponent == r.val) = true) :
    IsFundamental s := by
  have hDp := Solution₁.d_pos_of_one_lt_x hx
  obtain ⟨f,hf⟩ := IsFundamental.exists_of_not_isSquare hDp
    (Solution₁.d_nonsquare_of_one_lt_x hx)
  have hfx : b ≤ f.x := by
    by_contra! h
    have hfy := hf.2.1
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ f.y^2 by nlinarith) hDp.le
    have h2 := mul_pos (sub_pos.mpr h) (show 0 < b + f.x by linarith [hf.x_pos])
    nlinarith [f.prop_x]
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg (by omega : 0 < s.x) hy.le
  have hbound : n < B := by
    by_contra! h
    have h1 := pow_le_pow_right₀ hb.le h
    have h2 := pow_le_pow_left₀ (by omega : 0 ≤ b) hfx n
    have h3 := x_pow_lower hDp.le hf.x_pos hf.2.1 n
    rw [← hn] at h3
    linarith
  by_cases h1 : n=1
  · simpa [hn, h1] using hf
  have hnpos : 0 < n := by
    by_contra! hz
    rw [show n=0 by omega, pow_zero] at hn
    simp [hn] at hx
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h1
  have hrB := (Nat.le_of_dvd hnpos hd).trans_lt hbound
  obtain ⟨c,hmem,hcr⟩ := List.any_eq_true.mp (hcover ⟨r,hrB⟩ hr)
  have hc : c.Valid D s.x s.y := of_decide_eq_true (List.all_eq_true.mp hvalid c hmem)
  have he : c.exponent = r := by simpa using hcr
  obtain ⟨k,hk⟩ := hd
  apply (not_power hc (f^k) ?_).elim
  rw [hn,hk,he,Nat.mul_comm r k,pow_mul]

end A113609.Followup
