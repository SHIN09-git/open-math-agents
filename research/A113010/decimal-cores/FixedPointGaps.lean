import DecimalBounds
import FormalConjectures.OEIS.«113010»

/-! An exact gap in the decimal-length/modulo-nine sieve for OEIS A113010. -/
namespace A113010Gap

structure Family (w B E : ℕ) extends Scale w B E where
  width_mod : w ≡ 1 [MOD 9]
  base_mod : B ≡ 1 [MOD 9]
  exp_mod : E ≡ 1 [MOD 9]
  reduce : ∀ a : ℕ, a^E ≡ a^10 [MOD 9]

private theorem ten_mod (k : ℕ) : 10^k ≡ 1 [MOD 9] := by
  simpa using (show 10 ≡ 1 [MOD 9] by decide).pow k

private theorem positive_ten_exp (a k : ℕ) : a^(10^(k+1)) ≡ a^10 [MOD 9] := by
  have table : ∀ z : Fin 9, (z.val^10)^10 ≡ z.val^10 [MOD 9] := by decide +kernel
  have h := Nat.mod_modEq a 9
  have cycle : (a^10)^10 ≡ a^10 [MOD 9] :=
    ((h.symm.pow 10).pow 10).trans
      ((table ⟨a%9, Nat.mod_lt _ (by decide)⟩).trans (h.pow 10))
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [pow_succ (10:ℕ) (k+1), pow_mul]
    exact (ih.pow 10).trans cycle

private theorem ten_growth (w : ℕ) (hw : 10 ≤ w) : 2000*w ≤ 10^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih => rw [pow_succ]; omega

private theorem exp_exceeds_index (t : ℕ) : t < 10^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

theorem family (t : ℕ) (ht : 0 < t) :
    Family (10^t) (10^(10^t)) (10^(10^t-t)) := by
  have hx := exp_exceeds_index t
  have hw : 10 ≤ 10^t := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ t from ht)
    simpa using this
  refine ⟨⟨rfl, ?_, hw, ten_growth _ hw⟩, ten_mod _, ten_mod _, ten_mod _, ?_⟩
  · rw [← pow_add, Nat.add_sub_of_le hx.le]
  · intro a
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 10^t-t ≠ 0 by omega)
    rw [hk]
    exact positive_ten_exp a k

private theorem exp_two {w B E : ℕ} (C : Scale w B E) : 2 ≤ E := by
  by_contra! he
  have := Nat.mul_le_mul_left w (show E ≤ 1 by omega)
  rw [C.product, mul_one] at this
  have := C.large
  have := C.growth
  omega

private theorem below_gap {w B E d s : ℕ} (C : Scale w B E)
    (hl : B-w < d) (hr : d < B) (hd : Width (d^s) d) : False := by
  have hw := C.large
  have hg := C.growth
  have he := exp_two C
  have hD : 0 < d := by omega
  have hex : w*(E-1) = B-w := by
    rw [Nat.mul_sub, C.product, Nat.mul_one]
  by_cases hs : s < E
  · have hh := below_width (s:=E-1) C hl.le hr (by omega) (by omega)
    rw [hex] at hh
    have := width_mono hd hh (Nat.pow_le_pow_right hD (by omega))
    omega
  · have hh := below_width (s:=E) C hl.le hr (by omega) (by omega)
    rw [C.product] at hh
    have := width_mono hh hd (Nat.pow_le_pow_right hD (by omega))
    omega

private theorem reduced_residue {w B E j u d : ℕ} (F : Family w B E)
    (hd : d = B+w*j+u) : d^(E+j) ≡ (1+j+u)^(10+j) [MOD 9] := by
  have hD : d ≡ 1+j+u [MOD 9] := by
    rw [hd]
    simpa using (F.base_mod.add (F.width_mod.mul_right j)).add_right u
  calc
    d^(E+j) = d^E*d^j := pow_add _ _ _
    _ ≡ d^10*d^j [MOD 9] := (F.reduce d).mul_right _
    _ = d^(10+j) := (pow_add _ _ _).symm
    _ ≡ (1+j+u)^(10+j) [MOD 9] := hD.pow _

/-- Over the 98 possible pairs these rational inequalities and the congruence leave one pair. -/
theorem offset_table (j u : ℕ) (hj : j ≤ 13) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 7)
    (h₁ : 23*(u-1) ≤ 10*j+u+1) (h₂ : 5*j < 12*u)
    (hm : (1+j+u)^(10+j) ≡ 1+j [MOD 9]) : j = 13 ∧ u = 6 := by
  have check : ∀ a : Fin 14, ∀ b : Fin 8, 1 ≤ b.val →
      23*(b.val-1) ≤ 10*a.val+b.val+1 → 5*a.val < 12*b.val →
      (1+a.val+b.val)^(10+a.val) ≡ 1+a.val [MOD 9] → a.val=13 ∧ b.val=6 := by
    decide +kernel
  exact check ⟨j, by omega⟩ ⟨u, by omega⟩ hu₁ h₁ h₂ hm

private theorem above_only {w B E d s : ℕ} (F : Family w B E)
    (hl : B ≤ d) (hr : d ≤ B+13*w+6) (hp : Pass d s) :
    d = B+13*w+6 ∧ s=E+13 := by
  have hw := F.large
  have hg := F.growth
  have hB : 0 < B := by omega
  have hD : 0 < d := by omega
  obtain ⟨hlen, hmod⟩ := hp
  have hws : w*s < d := by
    by_contra! hn
    have ha : (10:ℕ)^d ≤ 10^(w*s) := Nat.pow_le_pow_right (by decide) hn
    have hb : (10:ℕ)^(w*s) ≤ d^s := by
      rw [pow_mul, ← F.base]
      exact Nat.pow_le_pow_left hl _
    exact (not_lt_of_ge (ha.trans hb)) hlen.2
  have hsj : s ≤ E+13 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left w (show E+14 ≤ s by omega)
    rw [Nat.mul_add, F.product] at hh
    omega
  have hsE : E ≤ s := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left w (show s+1 ≤ E by omega)
    rw [Nat.mul_add, Nat.mul_one, F.product] at hh
    have hsB : s ≤ B := by
      have := Nat.mul_le_mul_right E (show 1 ≤ w by omega)
      rw [one_mul, F.product] at this
      omega
    have hT : correction w d s ≤ (d:ℝ)-B := by
      have h₁ := (correction_bounds (s:=s) F.toScale hD).2
      have h₂ : (s:ℝ)*((d:ℝ)-B) ≤ (B:ℝ)*((d:ℝ)-B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsB) (sub_nonneg.mpr (by exact_mod_cast hl))
      exact le_of_mul_le_mul_left (h₁.trans h₂) (by exact_mod_cast hB)
    have hsmall : w*s+2 ≤ B := by omega
    have hsmall' : ((w*s:ℕ):ℝ)+2 ≤ B := by exact_mod_cast hsmall
    have hsep : ((d:ℝ)-B)+1 ≤ (d:ℝ)-((w*s:ℕ):ℝ)-1 := by linarith
    have hdB : (B:ℝ) ≤ d := by exact_mod_cast hl
    have hL : 1 < L := by linarith [log_ten_bounds.1]
    have hprod := mul_pos (show 0 < (d:ℝ)-((w*s:ℕ):ℝ)-1 by linarith) (sub_pos.mpr hL)
    have hlen' := ((width_correction (w:=w) hD).mp hlen).1
    linarith only [hprod, hsep, hT, hlen']
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hsE
  have hj : j ≤ 13 := by omega
  let u := d-w*(E+j)
  have hu : 1 ≤ u := by dsimp [u]; omega
  have deq : d = w*(E+j)+u := by dsimp [u]; omega
  have hd : d = B+w*j+u := by simpa [Nat.mul_add, F.product] using deq
  have hc : w*j+u ≤ 14*w := by omega
  obtain ⟨hT₁, hT₂⟩ := above_correction F.toScale hj hd hc
  obtain ⟨ha, hb⟩ := (width_correction (w:=w) hD).mp hlen
  have hdeq : (d:ℝ) = ((w*(E+j):ℕ):ℝ) + u := by exact_mod_cast deq
  rw [hdeq] at ha hb
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨hL₁,hL₂⟩ := log_ten_bounds
  have hcross₁ := mul_nonneg (show 0 ≤ (u:ℝ)-1 by linarith) (show 0 ≤ L-23/10 by linarith)
  have hcross₂ := mul_pos (show 0 < (u:ℝ) by linarith) (show 0 < 12/5-L by linarith)
  have hx : 23*((u:ℝ)-1) ≤ 10*j+u+1 := by linarith only [ha, hT₂, hcross₁]
  have hy : 5*(j:ℝ) < 12*u := by linarith only [hb, hT₁, hcross₂]
  have hx' : 23*(u-1) ≤ 10*j+u+1 := by
    have : (23:ℝ)*((u-1:ℕ):ℝ) ≤ 10*j+u+1 := by rwa [Nat.cast_sub hu, Nat.cast_one]
    exact_mod_cast this
  have hy' : 5*j < 12*u := by exact_mod_cast hy
  have hm := ((reduced_residue F hd).symm.trans hmod).trans (F.exp_mod.add_right j)
  obtain ⟨rfl, hu6⟩ := offset_table j u hj hu (by omega) hx' hy' hm
  constructor
  · omega
  · rfl

/-- Neither necessary test rejects the lower endpoint. -/
theorem lower_pass {w B E : ℕ} (F : Family w B E) : Pass (B-w) (E-1) := by
  have hw := F.large
  have hg := F.growth
  have he := exp_two F.toScale
  have hh := below_width (d:=B-w) (s:=E-1) F.toScale (by omega) (by omega) (by omega) (by omega)
  rw [Nat.mul_sub, F.product, Nat.mul_one] at hh
  have hD : B-w ≡ 0 [MOD 9] := by
    have hb := F.base_mod
    have hwm := F.width_mod
    unfold Nat.ModEq at *
    omega
  have hS : E-1 ≡ 0 [MOD 9] := by
    have hem := F.exp_mod
    unfold Nat.ModEq at *
    omega
  have hz := hD.pow (E-1)
  rw [zero_pow (by omega : E-1 ≠ 0)] at hz
  exact ⟨hh, hz.trans hS.symm⟩

/-- The upper endpoint really passes both tests. -/
theorem upper_pass {w B E : ℕ} (F : Family w B E) : Pass (B+13*w+6) (E+13) := by
  let d := B+13*w+6
  have hw := F.large
  have hd : d = B+w*13+6 := by dsimp [d]; omega
  have hD : 0 < d := by dsimp [d]; omega
  have deq : d = w*(E+13)+6 := by rw [Nat.mul_add, F.product, hd]
  obtain ⟨ht₁, ht₂⟩ := above_correction (j:=13) (u:=6) F.toScale (by omega) hd (by omega)
  have ht₁' : (13:ℝ) ≤ correction w d (E+13) := by exact_mod_cast ht₁
  have ht₂' : 10*correction w d (E+13) ≤ 137 := by exact_mod_cast ht₂
  change Pass d (E+13)
  constructor
  · apply (width_correction (w:=w) hD).mpr
    have hdeq : (d:ℝ) = ((w*(E+13):ℕ):ℝ)+6 := by exact_mod_cast deq
    rw [hdeq]
    constructor <;> linarith [log_ten_bounds.1, log_ten_bounds.2]
  · exact (reduced_residue F hd).trans
      ((show (1+13+6)^(10+13) ≡ 1+13 [MOD 9] by decide).trans (F.exp_mod.add_right 13).symm)

/-- Exact boundary of the simultaneous length and residue tests around 10^(10^t). -/
theorem sieve_gap (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let B := 10^w
    let E := 10^(w-t)
    Pass (B-w) (E-1) ∧ Pass (B+13*w+6) (E+13) ∧
      ∀ d s, B-w < d → d < B+13*w+6 → ¬ Pass d s := by
  dsimp only
  have F := family t ht
  refine ⟨lower_pass F, upper_pass F, ?_⟩
  intro d s hl hr hp
  by_cases hd : d < 10^(10^t)
  · exact below_gap F.toScale hl hd hp.1
  · have := (above_only F (by omega) hr.le hp).1
    omega

/-- The original upstream fixed-point equation admits no solution at any interior length. -/
theorem fixed_point_gap (t n : ℕ) (ht : 0 < t)
    (hfixed : OeisA113010.a n = n) :
    let w := 10^t
    let B := 10^w
    ¬ (B-w < (Nat.digits 10 n).length ∧ (Nat.digits 10 n).length < B+13*w+6) := by
  dsimp only
  rintro ⟨hl,hr⟩
  have hn : n ≠ 0 := by
    rintro rfl
    simp [OeisA113010.a_0] at hfixed
  have hlen : Width n (Nat.digits 10 n).length :=
    ⟨Nat.base_pow_length_digits_le 10 n (by decide) hn, Nat.lt_base_pow_length_digits (by decide)⟩
  have hmod := Nat.modEq_nine_digits_sum n
  change (Nat.digits 10 n).length ^ (Nat.digits 10 n).sum = n at hfixed
  apply (sieve_gap t ht).2.2 _ (Nat.digits 10 n).sum hl hr
  exact ⟨by rwa [hfixed], by rwa [hfixed]⟩

end A113010Gap
