import DecimalBounds

/-! A signed local estimate for the length of d^s, valid uniformly on both sides of 10^w. -/
namespace A113010Gap

private theorem log_precision : |1000*L-2303| ≤ 1 := by
  unfold L
  rw [Real.log_ten_eq, abs_le]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem real_strip {w B E d s T : ℝ}
    (hw : 80 ≤ w) (hg : 100000*w ≤ B) (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hp : w*E = B) (hlo : B-13*w ≤ d) (hhi : d ≤ B+27*w)
    (hbase : (w-1)*s ≤ d)
    (hslope₁ : s*(d-B) ≤ d*T) (hslope₂ : B*T ≤ s*(d-B))
    (hlen₁ : (d-w*s-1)*L ≤ T) (hlen₂ : T < (d-w*s)*L) :
    let j := s-E
    let u := d-w*s
    (-16 ≤ u) ∧ u ≤ 16 ∧ -14 ≤ j ∧ j ≤ 28 ∧
      2303*(u-1) ≤ 1000*j+267 ∧ 1000*j < 2303*u+267 := by
  dsimp only
  let j := s-E
  let u := d-w*s
  let c := d-B
  change (u-1)*L ≤ T at hlen₁
  change T < u*L at hlen₂
  change s*c ≤ d*T at hslope₁
  change B*T ≤ s*c at hslope₂
  have hwp : 0 < w := by linarith
  have hBp : 0 < B := by linarith
  have hDp : 0 < d := by linarith
  have hE80 : 80*E ≤ B := by linarith only [mul_le_mul_of_nonneg_right hw hE, hp]
  have hc₁ : -(13*w) ≤ c := by dsimp [c]; linarith
  have hc₂ : c ≤ 27*w := by dsimp [c]; linarith
  have hs' : 10*s ≤ 11*E := by
    by_contra! hh
    have hx := mul_pos (show 0 < w-1 by linarith) (sub_pos.mpr hh)
    linarith only [hx,hbase,hE80,hhi,hg,hp,hBp]
  have hws : 10*(w*s) ≤ 11*B := by linarith only [mul_le_mul_of_nonneg_left hs' hwp.le, hp]
  have hsc₁ := mul_le_mul_of_nonneg_left hc₁ hs
  have hsc₂ := mul_le_mul_of_nonneg_left hc₂ hs
  have ht₁ : -20 ≤ T := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg hDp (show T+20 < 0 by linarith)
    linarith only [hh,hslope₁,hsc₁,hws,hlo,hg,hBp]
  have ht₂ : T ≤ 30 := by
    by_contra! h
    have hh := mul_pos hBp (sub_pos.mpr h)
    linarith only [hh,hslope₂,hsc₂,hws,hBp]
  have hL : 2 < L := by linarith [log_ten_bounds.1]
  have hu₁ : -16 ≤ u := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < L by linarith)
    linarith only [hh,hlen₂,ht₁,hL]
  have hu₂ : u ≤ 16 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right (show 15 < u-1 by linarith) (show 0 < L by linarith)
    linarith only [hh,hlen₁,ht₂,hL]
  have hcj : c = w*j+u := by dsimp [c,j,u]; rw [← hp]; ring
  have hj₁ : -14 ≤ j := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hwp
    linarith only [hcj,hu₂,hc₁,hw,hh]
  have hj₂ : j ≤ 28 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hwp
    linarith only [hcj,hu₁,hc₂,hw,hh]
  have hju : s*c-j*d = E*u := by dsimp [c,j,u]; rw [← hp]; ring
  have hju' : s*c-B*j = E*u+j*c := by dsimp [c,j,u]; rw [← hp]; ring
  have hjabs : |j| ≤ 28 := abs_le.mpr ⟨by linarith, hj₂⟩
  have hcabs : |c| ≤ 27*w := abs_le.mpr ⟨by linarith, hc₂⟩
  have hjc : j*c ≤ 28*(27*w) := calc
    _ ≤ |j*c| := le_abs_self _
    _ = |j| * |c| := abs_mul _ _
    _ ≤ _ := mul_le_mul hjabs hcabs (abs_nonneg _) (by norm_num)
  have hTlo : j-1/4 ≤ T := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hDp
    have he := mul_le_mul_of_nonneg_left hu₁ hE
    linarith only [hh,he,hju,hslope₁,hE80,hlo,hg,hBp]
  have hThi : T ≤ j+1/4 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hBp
    have he := mul_le_mul_of_nonneg_left hu₂ hE
    linarith only [hh,he,hju',hslope₂,hE80,hjc,hg,hBp]
  have huabs : |u| ≤ 16 := abs_le.mpr ⟨hu₁,hu₂⟩
  have huabs' : |u-1| ≤ 17 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : |(u-1)*(1000*L-2303)| ≤ 17*1 := by
    rw [abs_mul]
    exact mul_le_mul huabs' log_precision (abs_nonneg _) (by norm_num)
  have h₂ : |u*(1000*L-2303)| ≤ 16*1 := by
    rw [abs_mul]
    exact mul_le_mul huabs log_precision (abs_nonneg _) (by norm_num)
  refine ⟨hu₁,hu₂,hj₁,hj₂,?_,?_⟩
  · linarith only [(abs_le.mp h₁).1, hlen₁, hThi]
  · linarith only [(abs_le.mp h₂).2, hlen₂, hTlo]

/-- A necessary rational strip in the integer offsets j=s-E and u=d-ws. -/
theorem signed_width_strip {w B E d s : ℕ} (C : Scale w B E) (hw : 80 ≤ w)
    (hg : 100000*w ≤ B) (hl : B ≤ d+13*w) (hr : d ≤ B+27*w)
    (hwidth : Width (d^s) d) :
    let j := (s:ℤ)-E
    let u := (d:ℤ)-(w:ℤ)*s
    (-16 ≤ u) ∧ u ≤ 16 ∧ -14 ≤ j ∧ j ≤ 28 ∧
      2303*(u-1) ≤ 1000*j+267 ∧ 1000*j < 2303*u+267 := by
  have hd : 0 < d := by omega
  have h₁₀ : (10:ℕ)^(w-1)*10 = B := by
    rw [← pow_succ, show w-1+1=w by omega, C.base]
  have hbase : (w-1)*s < d := by
    have hh : (10:ℕ)^((w-1)*s) < 10^d := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (show 10^(w-1) ≤ d by omega) _).trans_lt hwidth.2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hh
  have hbase' : ((w:ℝ)-1)*s ≤ d := by
    have hh : ((w-1:ℕ):ℝ)*s ≤ d := by exact_mod_cast hbase.le
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at hh
  obtain ⟨hc₁,hc₂⟩ := correction_bounds (s:=s) C hd
  obtain ⟨h1,h2⟩ := (width_correction (w:=w) hd).mp hwidth
  push_cast at h1 h2
  have hlo : (B:ℝ)-13*w ≤ d := by
    have hh : (B:ℝ) ≤ d+13*w := by exact_mod_cast hl
    linarith
  have h := real_strip (w:=(w:ℝ)) (B:=(B:ℝ)) (E:=(E:ℝ)) (d:=(d:ℝ)) (s:=(s:ℝ))
    (by exact_mod_cast hw) (by exact_mod_cast hg) (by positivity) (by positivity)
    (by exact_mod_cast C.product) hlo (by exact_mod_cast hr) hbase' hc₁ hc₂
    (by linarith only [h1]) (by linarith only [h2])
  dsimp only at h ⊢
  exact_mod_cast h

end A113010Gap
