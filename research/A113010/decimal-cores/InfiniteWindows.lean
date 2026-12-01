import UniformLengthStrip
import FixedPointGaps

/-! Uniform exclusion windows at w=10^t and w=8*10^t. -/
namespace A113010Gap

private structure Offset (w B E d s x y : ℕ) : Prop where
  xb : x < 43
  yb : y < 33
  exp : s+14 = E+x
  base : d+14*w+16 = B+w*x+y
  low : 2303*y+14000 ≤ 1000*x+39418
  high : 1000*x+22581 < 2303*y

private theorem offsets {w B E d s : ℕ} (C : Scale w B E)
    (hw : 80 ≤ w) (hg : 100000*w ≤ B) (hl : B ≤ d+13*w) (hr : d ≤ B+27*w)
    (hd : Width (d^s) d) : ∃ x y, Offset w B E d s x y := by
  obtain ⟨hu₁,hu₂,hj₁,hj₂,hlow,hhigh⟩ := signed_width_strip C hw hg hl hr hd
  let x := ((s:ℤ)-E+14).toNat
  let y := ((d:ℤ)-(w:ℤ)*s+16).toNat
  have hx : (x:ℤ) = (s:ℤ)-E+14 := Int.toNat_of_nonneg (by omega)
  have hy : (y:ℤ) = (d:ℤ)-(w:ℤ)*s+16 := Int.toNat_of_nonneg (by omega)
  have hprod : (w:ℤ)*E = B := by exact_mod_cast C.product
  have hbase : (d:ℤ)+14*w+16 = B+(w:ℤ)*x+y := by rw [hx,hy,← hprod]; ring
  exact ⟨x,y,by constructor <;> first | exact_mod_cast hbase | omega⟩

private theorem table_one (x y : ℕ) (hx : x < 43) (hy : y < 33)
    (hl : 2303*y+14000 ≤ 1000*x+39418) (hr : 1000*x+22581 < 2303*y)
    (h1 : 2 ≤ x) (h2 : x=2 → 12 ≤ y) (h3 : x ≤ 40) (h4 : x=40 → y ≤ 27)
    (hc : (7+x+y)^(2+x%6) ≡ 5+x [MOD 9]) :
    (x=13 ∧ y=16) ∨ (x=14 ∧ y=16) ∨ (x=27 ∧ y=22) := by
  have h : ∀ i : Fin 43, ∀ k : Fin 33,
      2303*k.val+14000 ≤ 1000*i.val+39418 → 1000*i.val+22581 < 2303*k.val →
      2 ≤ i.val → (i.val=2 → 12 ≤ k.val) → i.val ≤ 40 → (i.val=40 → k.val ≤ 27) →
      (7+i.val+k.val)^(2+i.val%6) ≡ 5+i.val [MOD 9] →
      (i.val=13 ∧ k.val=16) ∨ (i.val=14 ∧ k.val=16) ∨ (i.val=27 ∧ k.val=22) := by
    decide +kernel
  exact h ⟨x,hx⟩ ⟨y,hy⟩ hl hr h1 h2 h3 h4 hc

private theorem table_eight (x y : ℕ) (hx : x < 43) (hy : y < 33)
    (hl : 2303*y+14000 ≤ 1000*x+39418) (hr : 1000*x+22581 < 2303*y)
    (h1 : 10 ≤ x) (h2 : x=10 → 16 ≤ y) (h3 : x ≤ 29) (h4 : x=29 → y ≤ 22)
    (hc : (8+8*x+y)^(2+(x+4)%6) ≡ 3+x [MOD 9]) : False := by
  have h : ∀ i : Fin 43, ∀ k : Fin 33,
      2303*k.val+14000 ≤ 1000*i.val+39418 → 1000*i.val+22581 < 2303*k.val →
      10 ≤ i.val → (i.val=10 → 16 ≤ k.val) → i.val ≤ 29 → (i.val=29 → k.val ≤ 22) →
      ¬ (8+8*i.val+k.val)^(2+(i.val+4)%6) ≡ 3+i.val [MOD 9] := by
    decide +kernel
  exact h ⟨x,hx⟩ ⟨y,hy⟩ hl hr h1 h2 h3 h4 hc

private theorem clip {w x y lo hi a b : ℕ} (hy : y < w) (hb : b < w)
    (hlo : w*lo+a ≤ w*x+y) (hhi : w*x+y ≤ w*hi+b) :
    lo ≤ x ∧ (x=lo → a ≤ y) ∧ x ≤ hi ∧ (x=hi → y ≤ b) := by
  refine ⟨?_,by rintro rfl; omega,?_,by rintro rfl; omega⟩
  · by_contra! h
    have hh := Nat.mul_le_mul_left w (show x+1 ≤ lo by omega)
    rw [Nat.mul_add,mul_one] at hh
    omega
  · by_contra! h
    have hh := Nat.mul_le_mul_left w (show hi+1 ≤ x by omega)
    rw [Nat.mul_add,mul_one] at hh
    omega

private theorem power_reduce (d s : ℕ) (hs : 2 ≤ s) :
    d^s ≡ d^(2+(s-2)%6) [MOD 9] := by
  have tab : ∀ z : Fin 9, z.val^8 ≡ z.val^2 [MOD 9] := by decide +kernel
  have h := Nat.mod_modEq d 9
  have h8 : d^8 ≡ d^2 [MOD 9] := (h.symm.pow 8).trans
    ((tab ⟨d%9,Nat.mod_lt _ (by decide)⟩).trans (h.pow 2))
  have cyc : ∀ k : ℕ, d^(2+6*k) ≡ d^2 [MOD 9] := by
    intro k
    induction k with
    | zero => exact Nat.ModEq.refl _
    | succ k ih =>
      rw [show 2+6*(k+1)=(2+6*k)+6 by omega,pow_add]
      exact (ih.mul_right _).trans (by rwa [← pow_add])
  let r := (s-2)%6
  let k := (s-2)/6
  have he : s = (2+6*k)+r := by dsimp [k,r]; omega
  calc
    d^s = d^(2+6*k)*d^r := by rw [← pow_add,← he]
    _ ≡ d^2*d^r [MOD 9] := (cyc k).mul_right _
    _ = d^(2+r) := (pow_add _ _ _).symm

private theorem d_mod {w B E d s x y a : ℕ} (O : Offset w B E d s x y)
    (hw : w ≡ a [MOD 9]) (hB : B ≡ 1 [MOD 9]) :
    d+14*a+16 ≡ 1+a*x+y [MOD 9] := by
  have h₁ := ((Nat.ModEq.refl d).add (hw.mul_left 14)).add_right 16
  have h₂ := (hB.add (hw.mul_right x)).add_right y
  rw [← O.base] at h₂
  exact h₁.symm.trans h₂

private theorem exp_large {w B E : ℕ} (C : Scale w B E) (hg : 100000*w ≤ B) :
    100000 ≤ E := by
  apply Nat.le_of_mul_le_mul_left (c:=w) _ (by have := C.large; omega)
  rw [C.product,mul_comm w 100000]
  exact hg

private theorem ten_growth' (w : ℕ) (hw : 10 ≤ w) : 100000*w ≤ 10^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih => rw [pow_succ]; omega

private theorem ten9 (k : ℕ) : 10^k ≡ 1 [MOD 9] := by
  simpa using (show 10 ≡ 1 [MOD 9] by decide).pow k

private theorem ten6 (k : ℕ) (hk : 0 < k) : 10^k ≡ 4 [MOD 6] := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction z with
  | zero => decide
  | succ z ih => rw [pow_succ (10:ℕ) (z+1)]; exact (ih.mul_right 10).trans (by decide)

private theorem index_lt (k : ℕ) : k < 10^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem first_sieve {w B E d s : ℕ} (C : Scale w B E) (hw : 80 ≤ w)
    (hw9 : w ≡ 1 [MOD 9]) (he9 : E ≡ 1 [MOD 9]) (he6 : E ≡ 4 [MOD 6])
    (hl : B ≤ d+12*w+4) (hr : d ≤ B+26*w+11) (ha : Pass d s) :
    (d=B-w ∧ s=E-1) ∨ (d=B+13*w+6 ∧ s=E+13) := by
  have hg : 100000*w ≤ B := C.base ▸ ten_growth' w C.large
  obtain ⟨x,y,O⟩ := offsets C hw hg (by omega) (by omega) ha.1
  have hd := O.base
  have he := O.exp
  have hE := exp_large C hg
  have hs : 2 ≤ s := by omega
  have hdx := d_mod O hw9 (C.base ▸ ten9 w)
  have hs9 : s+14 ≡ 1+x [MOD 9] := he ▸ he9.add_right x
  have hs6 : s+14 ≡ 4+x [MOD 6] := he ▸ he6.add_right x
  have hd' : d ≡ 7+x+y [MOD 9] := by unfold Nat.ModEq at *; omega
  have hs' : s ≡ 5+x [MOD 9] := by unfold Nat.ModEq at *; omega
  have he' : (s-2)%6=x%6 := by unfold Nat.ModEq at hs6; omega
  have hpow := power_reduce d s hs
  rw [he'] at hpow
  have hmod := ((hd'.pow (2+x%6)).symm.trans (hpow.symm.trans ha.2)).trans hs'
  have hy := O.yb
  obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := clip (x:=x) (lo:=2) (hi:=40) (a:=12) (b:=27)
    (show y < w by omega) (by omega) (by omega) (by omega)
  rcases table_one x y O.xb O.yb O.low O.high hl₁ hl₂ hr₁ hr₂ hmod with h|h|h
  · obtain ⟨rfl,rfl⟩ := h
    left
    constructor <;> omega
  · obtain ⟨rfl,rfl⟩ := h
    have hdb : d=B := by omega
    have hse : s=E := by omega
    have hn := ha.1.2
    rw [hdb,hse,C.base,← pow_mul,C.product,C.base] at hn
    exact (lt_irrefl _ hn).elim
  · obtain ⟨rfl,rfl⟩ := h
    right
    constructor <;> omega

private theorem eight_sieve {w B E d s : ℕ} (C : Scale w B E) (hw : 80 ≤ w)
    (hw9 : w ≡ 8 [MOD 9]) (he9 : E ≡ 8 [MOD 9]) (he6 : E ≡ 2 [MOD 6])
    (hl : B ≤ d+4*w) (hr : d ≤ B+15*w+6) : ¬ Pass d s := by
  intro ha
  have hg : 100000*w ≤ B := C.base ▸ ten_growth' w C.large
  obtain ⟨x,y,O⟩ := offsets C hw hg (by omega) (by omega) ha.1
  have hd := O.base
  have he := O.exp
  have hE := exp_large C hg
  have hs : 2 ≤ s := by omega
  have hdx := d_mod O hw9 (C.base ▸ ten9 w)
  have hs9 : s+14 ≡ 8+x [MOD 9] := he ▸ he9.add_right x
  have hs6 : s+14 ≡ 2+x [MOD 6] := he ▸ he6.add_right x
  have hd' : d ≡ 8+8*x+y [MOD 9] := by unfold Nat.ModEq at *; omega
  have hs' : s ≡ 3+x [MOD 9] := by unfold Nat.ModEq at *; omega
  have he' : (s-2)%6=(x+4)%6 := by unfold Nat.ModEq at hs6; omega
  have hpow := power_reduce d s hs
  rw [he'] at hpow
  have hmod := ((hd'.pow (2+(x+4)%6)).symm.trans (hpow.symm.trans ha.2)).trans hs'
  have hy := O.yb
  obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := clip (x:=x) (lo:=10) (hi:=29) (a:=16) (b:=22)
    (show y < w by omega) (by omega) (by omega) (by omega)
  exact table_eight x y O.xb O.yb O.low O.high hl₁ hl₂ hr₁ hr₂ hmod

/-- On the original centers the wider interval admits exactly the same two pairs as
the original pair of endpoints. The old endpoint pass theorems supply the converse. -/
theorem wider_original (t d s : ℕ) (ht : 2 ≤ t) :
    let w := 10^t
    let B := 10^w
    let E := 10^(w-t)
    B-12*w-4 ≤ d → d ≤ B+26*w+11 → Pass d s →
      (d=B-w ∧ s=E-1) ∨ (d=B+13*w+6 ∧ s=E+13) := by
  dsimp only
  intro hl hr hp
  have F := family t (by omega)
  have hw : 100 ≤ 10^t := Nat.pow_le_pow_right (by decide : 0 < 10) ht
  apply first_sieve F.toScale (by omega) F.width_mod F.exp_mod _ (by omega) hr hp
  exact ten6 _ (by have := index_lt t; omega)

/-- A full closed gap for the separate infinite family w=8*10^t, including the two
relative positions at which the original family passed the tests. -/
theorem eight_closed_sieve (t d s : ℕ) (ht : 0 < t) :
    let w := 8*10^t
    let B := 10^w
    B-4*w ≤ d → d ≤ B+15*w+6 → ¬ Pass d s := by
  let w := 8*10^t
  let k := w-(t+3)
  let E := 125*10^k
  have hx := index_lt t
  have hten : 10 ≤ 10^t := Nat.pow_le_pow_right (by decide : 0 < 10) ht
  have hw : 80 ≤ w := by dsimp [w]; omega
  have hk : 0 < k := by dsimp [k,w]; omega
  have hsum : 3+t+k=w := by dsimp [k]; omega
  have prod : w*E=10^w := calc
    _ = 10^3 * 10^t * 10^k := by dsimp [w,E]; ring
    _ = _ := by rw [← pow_add,← pow_add,hsum]
  have C : Scale w (10^w) E := ⟨rfl,prod,by omega,by
    have := ten_growth' w (by omega); omega⟩
  have hw9 : w ≡ 8 [MOD 9] := by simpa [w] using (ten9 t).mul_left 8
  have he9 : E ≡ 8 [MOD 9] :=
    ((ten9 k).mul_left 125).trans (by decide)
  have he6 : E ≡ 2 [MOD 6] :=
    ((ten6 k hk).mul_left 125).trans (by decide)
  change 10^w-4*w ≤ d → d ≤ 10^w+15*w+6 → ¬ Pass d s
  intro hl hr
  exact eight_sieve C hw hw9 he9 he6 (by omega) hr

theorem fixed_pass {n : ℕ} (hf : OeisA113010.a n = n) :
    Pass (Nat.digits 10 n).length (Nat.digits 10 n).sum := by
  have hn : n ≠ 0 := by rintro rfl; simp [OeisA113010.a_0] at hf
  change (Nat.digits 10 n).length^(Nat.digits 10 n).sum = n at hf
  constructor
  · rw [hf]
    exact ⟨Nat.base_pow_length_digits_le 10 n (by decide) hn, Nat.lt_base_pow_length_digits (by decide)⟩
  · rw [hf]
    exact Nat.modEq_nine_digits_sum n

/-- A fixed point in the original window must have one of these exact pairs
of decimal digit length and decimal digit sum. -/
theorem wider_original_fixed (t n : ℕ) (ht : 2 ≤ t) (hf : OeisA113010.a n = n) :
    let w := 10^t
    let B := 10^w
    let E := 10^(w-t)
    let d := (Nat.digits 10 n).length
    let s := (Nat.digits 10 n).sum
    B-12*w-4 ≤ d → d ≤ B+26*w+11 →
      (d=B-w ∧ s=E-1) ∨ (d=B+13*w+6 ∧ s=E+13) := by
  dsimp only
  intro hl hr
  exact wider_original t _ _ ht hl hr (fixed_pass hf)

theorem eight_closed_fixed (t n : ℕ) (ht : 0 < t) (hf : OeisA113010.a n = n) :
    let w := 8*10^t
    let B := 10^w
    ¬ (B-4*w ≤ (Nat.digits 10 n).length ∧ (Nat.digits 10 n).length ≤ B+15*w+6) := by
  dsimp only
  rintro ⟨hl,hr⟩
  exact eight_closed_sieve t _ _ ht hl hr (fixed_pass hf)

end A113010Gap
