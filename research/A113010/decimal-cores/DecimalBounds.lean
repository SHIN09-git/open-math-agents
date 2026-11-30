import Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quantitative decimal-length estimates for bases close to a power of ten. -/
namespace A113010Gap

/-- The positive integer n has d decimal digits. -/
def Width (n d : ℕ) : Prop := 10 ^ d ≤ 10 * n ∧ n < 10 ^ d

/-- The decimal-length and digit-sum-modulo-nine necessary conditions. -/
def Pass (d s : ℕ) : Prop := Width (d ^ s) d ∧ d ^ s ≡ s [MOD 9]

theorem width_mono {n m k l : ℕ} (hn : Width n k) (hm : Width m l)
    (h : n ≤ m) : k ≤ l := by
  by_contra! hk
  have hp : 10 ^ (l+1) ≤ (10 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [pow_succ] at hp
  obtain ⟨hn₁, _⟩ := hn
  obtain ⟨_, hm₂⟩ := hm
  omega

noncomputable abbrev L : ℝ := Real.log 10

theorem log_ten_bounds : 23 / 10 < L ∧ L < 12 / 5 := by
  unfold L
  rw [Real.log_ten_eq]
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem width_log {d s k : ℕ} (hd : 0 < d) :
    Width (d^s) k ↔ (k : ℝ) * L ≤ L + (s : ℝ) * Real.log d ∧
      (s : ℝ) * Real.log d < (k : ℝ) * L := by
  have hc : Width (d^s) k ↔ (10 : ℝ)^k ≤ 10 * (d : ℝ)^s ∧ (d : ℝ)^s < (10 : ℝ)^k := by
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor
    all_goals first | exact_mod_cast ha | exact_mod_cast hb
  rw [hc]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
      ← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  simp only [Real.log_pow, L]

/-- B = 10^w and E = B/w. The estimates below only require this coarse growth bound. -/
structure Scale (w B E : ℕ) : Prop where
  base : B = 10^w
  product : w * E = B
  large : 10 ≤ w
  growth : 2000*w ≤ B

/-- The correction to the logarithm of d^s relative to B^s. -/
noncomputable abbrev correction (w d s : ℕ) : ℝ :=
  (s : ℝ) * (Real.log d - (w : ℝ)*L)

theorem width_correction {w d s k : ℕ} (hd : 0 < d) :
    Width (d^s) k ↔ (k : ℝ)*L ≤ L + ((w*s : ℕ) : ℝ)*L + correction w d s ∧
      ((w*s : ℕ) : ℝ)*L + correction w d s < (k : ℝ)*L := by
  rw [width_log hd]
  unfold correction
  push_cast
  ring_nf

private theorem log_slope {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x-y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' : Real.log x - Real.log y ≤ (x-y)/y := by
    rwa [sub_div, div_self hy.ne']
  exact (mul_comm y _ ▸ (le_div_iff₀ hy).mp h' : y * (Real.log x - Real.log y) ≤ x-y)

theorem correction_bounds {w B E d s : ℕ} (C : Scale w B E) (hd : 0 < d) :
    (s : ℝ)*(d-B) ≤ (d : ℝ)*correction w d s ∧
    (B : ℝ)*correction w d s ≤ (s : ℝ)*(d-B) := by
  have hB : 0 < (B : ℝ) := by rw [C.base]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : Real.log (B : ℝ) = (w : ℝ)*L := by
    rw [C.base, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  unfold correction
  rw [← hb]
  have h₁ := mul_le_mul_of_nonneg_left (log_slope hB hd') (Nat.cast_nonneg s : 0 ≤ (s : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (log_slope hd' hB) (Nat.cast_nonneg s : 0 ≤ (s : ℝ))
  constructor <;> linarith only [h₁, h₂]

/-- Below B the exponents E-1 and E both have an exactly determined output length. -/
theorem below_width {w B E d s : ℕ} (C : Scale w B E)
    (hd₁ : B-w ≤ d) (hd₂ : d < B) (hs₁ : 0 < s) (hs₂ : s ≤ E) :
    Width (d^s) (w*s) := by
  have hw := C.large
  have hg := C.growth
  have hd : 0 < d := by omega
  have hbd : B ≤ 2*d := by omega
  have hdw : B ≤ d+w := by omega
  have hp : (s : ℝ)*((B : ℝ)-d) ≤ B := calc
    _ ≤ (E : ℝ) * w := by
      apply mul_le_mul
      · exact_mod_cast hs₂
      · have hh : (B : ℝ) ≤ d+w := by exact_mod_cast hdw
        linarith
      · exact sub_nonneg.mpr (by exact_mod_cast hd₂.le)
      · positivity
    _ = B := by exact_mod_cast (mul_comm E w).trans C.product
  have hds : (B : ℝ) ≤ 2*d := by exact_mod_cast hbd
  have hb' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hneg : (s : ℝ)*((d : ℝ)-B) < 0 := mul_neg_of_pos_of_neg
    (by exact_mod_cast hs₁) (sub_neg.mpr (by exact_mod_cast hd₂))
  obtain ⟨hl, hu⟩ := correction_bounds (s := s) C hd
  have hTneg : correction w d s < 0 := by
    by_contra! h
    linarith only [mul_nonneg hb'.le h, hu, hneg]
  have hTlow : -2 ≤ correction w d s := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg (show (0:ℝ)<d by exact_mod_cast hd)
      (show correction w d s + 2 < 0 by linarith)
    linarith only [hh, hl, hp, hds]
  apply (width_correction (w:=w) hd).mpr
  constructor <;> linarith [log_ten_bounds.1]

/-- For d=B+w*j+u and s=E+j the logarithmic correction lies between j
and j+(u+1)/10. All variables are natural numbers. -/
theorem above_correction {w B E d j u : ℕ} (C : Scale w B E)
    (hj : j ≤ 13) (hd : d = B + w*j + u) (hc : w*j+u ≤ 14*w) :
    (j : ℝ) ≤ correction w d (E+j) ∧
    10*correction w d (E+j) ≤ 10*j+u+1 := by
  have hw := C.large
  have hg := C.growth
  have hB : 0 < B := by omega
  have hD : 0 < d := by omega
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hD' : (0:ℝ)<d := by exact_mod_cast hD
  have hE : 10*E ≤ B := by
    rw [← C.product]
    exact Nat.mul_le_mul_right E hw
  have hjc : 10*j*(w*j+u) ≤ B := calc
    _ ≤ 10*13*(14*w) := Nat.mul_le_mul (by omega) hc
    _ ≤ B := by omega
  obtain ⟨hl, hu⟩ := correction_bounds (s:=E+j) C hD
  have hid : (E+j)*(w*j+u) = B*j+E*u+j*(w*j+u) := by rw [← C.product]; ring
  have hid' : (E+j)*(w*j+u) = j*d+E*u := by rw [hd, ← C.product]; ring
  have hdiff : (d : ℝ)-B = ((w*j+u : ℕ) : ℝ) := by rw [hd]; push_cast; ring
  rw [hdiff, ← Nat.cast_mul] at hl hu
  constructor
  · rw [hid'] at hl
    push_cast at hl
    have hEu : 0 ≤ (E:ℝ)*u := by positivity
    apply le_of_mul_le_mul_left (a := (d:ℝ)) _ hD'
    linarith only [hl, hEu]
  · have hsum : 10*((E+j)*(w*j+u)) ≤ B*(10*j+u+1) := by
      rw [hid]
      nlinarith only [Nat.mul_le_mul_right u hE, hjc]
    have hsum' : 10*(((E+j)*(w*j+u) : ℕ) : ℝ) ≤ (B:ℝ)*(10*j+u+1) := by
      exact_mod_cast hsum
    apply le_of_mul_le_mul_left (a := (B : ℝ)) _ hB'
    linarith only [hu, hsum']

end A113010Gap
