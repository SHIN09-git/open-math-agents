import GlobalSpacing

/-! Counts over arbitrary intervals and a uniform zero-density theorem on digit lengths. -/
namespace A113010Gap

private theorem chunk_count {k a : ℕ} (hk : 0 < k) (ha : 10^k ≤ a) (q : ℕ)
    (F : Finset ℕ) (hF : ∀ d ∈ F, a ≤ d ∧ d < a+k*q ∧ ∃ s : ℕ, Width (d^s) d) :
    F.card ≤ 2*q := by
  classical
  induction q generalizing F with
  | zero =>
    have he : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨h1,h2,_⟩ := hF d hd
      simp at h2
      omega
    simp [he]
  | succ q ih =>
    let p := fun d : ℕ => d < a+k*q
    have hl := ih (F.filter p) (by
      intro d hd
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hd
      exact ⟨(hF d hm).1,hl,(hF d hm).2.2⟩)
    have hr := global_interval_card (a:=a+k*q) hk (by omega) (F.filter (fun d => ¬ p d)) (by
      intro d hd
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,he,hs⟩ := hF d hm
      dsimp [p] at hn
      rw [Nat.mul_succ] at he
      exact ⟨by omega,by omega,hs⟩)
    have hcount := Finset.card_filter_add_card_filter_not (s:=F) p
    omega

/-- A uniform count for any starting length a, including starts below the threshold. -/
theorem uniform_length_count {k : ℕ} (hk : 0 < k) (a R : ℕ) (F : Finset ℕ)
    (hF : ∀ d ∈ F, a ≤ d ∧ d < a+R ∧ ∃ s : ℕ, Width (d^s) d) :
    F.card ≤ 10^k+2*(R/k+1) := by
  classical
  let p := fun d : ℕ => d < 10^k
  have hl : (F.filter p).card ≤ 10^k := calc
    _ ≤ (Finset.range (10^k)).card := Finset.card_le_card (fun d hd =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hd).2)
    _ = _ := Finset.card_range _
  let base := max a (10^k)
  have hb : 10^k ≤ base := le_max_right _ _
  have ha : a ≤ base := le_max_left _ _
  have hcover : R < k*(R/k+1) := by
    have h1 := Nat.mod_add_div R k
    have h2 := Nat.mod_lt R hk
    rw [Nat.mul_add,mul_one]
    omega
  have hh := chunk_count hk hb (R/k+1) (F.filter (fun d => ¬ p d)) (by
    intro d hd
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1,h2,hs⟩ := hF d hm
    dsimp [p] at hn
    exact ⟨max_le h1 (by omega),by omega,hs⟩)
  have hcount := Finset.card_filter_add_card_filter_not (s:=F) p
  omega

/-- Uniform zero upper density: for any b>0, every sufficiently long interval
has at most a 1/b proportion of length-compatible candidates. -/
theorem uniform_zero_density (b : ℕ) (hb : 0 < b) :
    ∃ R₀ : ℕ, ∀ a R : ℕ, R₀ ≤ R → ∀ F : Finset ℕ,
      (∀ d ∈ F, a ≤ d ∧ d < a+R ∧ ∃ s : ℕ, Width (d^s) d) → b*F.card ≤ R := by
  let k := 4*b
  refine ⟨2*b*(10^k+2),?_⟩
  intro a R hR F hF
  have hc := uniform_length_count (k:=k) (by dsimp [k]; omega) a R F hF
  have hh := Nat.mul_le_mul_left (2*b) hc
  have hd := Nat.mul_div_le R k
  change 4*b*(R/k) ≤ R at hd
  nlinarith only [hh,hd,hR]

/-- The same zero-density statement for lengths of fixed points of the upstream function. -/
theorem fixed_lengths_zero_density (b : ℕ) (hb : 0 < b) :
    ∃ R₀ : ℕ, ∀ a R : ℕ, R₀ ≤ R → ∀ F : Finset ℕ,
      (∀ d ∈ F, a ≤ d ∧ d < a+R ∧ ∃ n : ℕ, OeisA113010.a n=n ∧
        (Nat.digits 10 n).length=d) → b*F.card ≤ R := by
  obtain ⟨R₀,H⟩ := uniform_zero_density b hb
  refine ⟨R₀,?_⟩
  intro a R hR F hF
  apply H a R hR F
  intro d hd
  obtain ⟨h1,h2,n,hfix,rfl⟩ := hF d hd
  have hn : n ≠ 0 := by rintro rfl; simp [OeisA113010.a_0] at hfix
  change (Nat.digits 10 n).length^(Nat.digits 10 n).sum=n at hfix
  refine ⟨h1,h2,(Nat.digits 10 n).sum,?_⟩
  rw [hfix]
  exact ⟨Nat.base_pow_length_digits_le 10 n (by decide) hn,Nat.lt_base_pow_length_digits (by decide)⟩

end A113010Gap
