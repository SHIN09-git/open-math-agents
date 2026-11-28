import FiveAP117Overlap

/-! The only published numerical input in this file is the upper bound at 115.
The local overlap theorem and the 68-element witness do not use that input. -/
namespace FiveAP117

private theorem restrict_free {s t : Finset ℕ} (h : NoFive s) (sub : t ⊆ s) : NoFive t :=
  fun a d hd h₀ h₁ h₂ h₃ h₄ => h a d hd (sub h₀) (sub h₁) (sub h₂) (sub h₃) (sub h₄)

private theorem bound115
    (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67) {s : Finset ℕ}
    (inside : s ⊆ Finset.Icc 1 115) (free : NoFive s) : s.card ≤ 67 := by
  apply le_trans _ previous
  apply le_csSup
  · refine ⟨(Finset.Icc 1 115).card, ?_⟩
    rintro _ ⟨t,ht,_,rfl⟩
    exact Finset.card_le_card ht
  · exact ⟨s, inside, registered_free free, rfl⟩

private theorem both_ends {s t : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (size : s.card = 69)
    (inside : s \ t ⊆ {a,b}) (cap : (s ∩ t).card ≤ 67) : a ∈ s ∧ b ∈ s := by
  have hc := Finset.card_sdiff_add_card_inter s t
  have paircard : ({a,b} : Finset ℕ).card = 2 := by simp [hab]
  have eq : s \ t = {a,b} := Finset.eq_of_subset_of_card_le inside (by omega)
  have sub : ({a,b} : Finset ℕ) ⊆ s := eq ▸ Finset.sdiff_subset
  exact ⟨sub (by simp), sub (by simp)⟩

private theorem right_cap (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67)
    {s : Finset ℕ} (free : NoFive s) : (s ∩ Finset.Icc 3 117).card ≤ 67 := by
  let t := s ∩ Finset.Icc 3 117
  let u := t.image (fun x => x-2)
  have bounded {x : ℕ} (hx : x ∈ t) : 3 ≤ x ∧ x ≤ 117 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
  have inside : u ⊆ Finset.Icc 1 115 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have := bounded hx
    exact Finset.mem_Icc.mpr (by constructor <;> omega)
  have lift' {x : ℕ} (hx : x ∈ u) : x+2 ∈ s := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have := bounded hy
    rw [Nat.sub_add_cancel (by omega : 2 ≤ y)]
    exact (Finset.mem_inter.mp hy).1
  have clean : NoFive u := by
    intro a d hd h₀ h₁ h₂ h₃ h₄
    apply free (a+2) d hd (lift' h₀)
    · simpa only [Nat.add_right_comm a d 2] using lift' h₁
    · simpa only [Nat.add_right_comm a (2*d) 2] using lift' h₂
    · simpa only [Nat.add_right_comm a (3*d) 2] using lift' h₃
    · simpa only [Nat.add_right_comm a (4*d) 2] using lift' h₄
  have hu := bound115 previous inside clean
  have he : u.card = t.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy hxy
    have := bounded hx
    have := bounded hy
    dsimp at hxy
    omega
  simpa only [he] using hu

/-- Removing the last two sites changes the maximum by at most two. -/
theorem upper_given_115 (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67)
    {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 117) (free : NoFive s) : s.card ≤ 69 := by
  let t := Finset.Icc 1 115
  have c : (s ∩ t).card ≤ 67 :=
    bound115 previous Finset.inter_subset_right (restrict_free free Finset.inter_subset_left)
  have sub : s \ t ⊆ {116,117} := by
    intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (inside (Finset.mem_sdiff.mp hx).1)
    have hnot : ¬(1 ≤ x ∧ x ≤ 115) := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_Icc.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h := Finset.card_le_card sub
  have h₂ : ({116,117} : Finset ℕ).card = 2 := by decide
  have := Finset.card_sdiff_add_card_inter s t
  omega

theorem pins_given_115 (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67)
    {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 117) (size : s.card = 69)
    (free : NoFive s) : pins ⊆ s := by
  have hR : s \ Finset.Icc 1 115 ⊆ {116,117} := by
    intro x hx
    have a := Finset.mem_Icc.mp (inside (Finset.mem_sdiff.mp hx).1)
    have b : ¬(1 ≤ x ∧ x ≤ 115) := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_Icc.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hL : s \ Finset.Icc 3 117 ⊆ {1,2} := by
    intro x hx
    have a := Finset.mem_Icc.mp (inside (Finset.mem_sdiff.mp hx).1)
    have b : ¬(3 ≤ x ∧ x ≤ 117) := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_Icc.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have left := both_ends (by decide : (1:ℕ) ≠ 2) size hL (right_cap previous free)
  have right := both_ends (by decide : (116:ℕ) ≠ 117) size hR
    (bound115 previous Finset.inter_subset_right (restrict_free free Finset.inter_subset_left))
  intro x hx
  simp only [pins, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h
  · exact h ▸ left.1
  · exact h ▸ left.2
  · exact h ▸ right.1
  · exact h ▸ right.2

theorem retained_given_115 (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67)
    {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 117) (size : s.card = 69)
    (free : NoFive s) : (s ∩ oldSet).card ≤ 57 :=
  retained_at_most_57 inside size (pins_given_115 previous inside size free) free

/-- The two remaining values, stated directly in the extremal function of the problem. -/
theorem remaining_values (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67) :
    Set.IsAPOfLengthFree.maxCard 5 117 = 68 ∨ Set.IsAPOfLengthFree.maxCard 5 117 = 69 := by
  have upper : Set.IsAPOfLengthFree.maxCard 5 117 ≤ 69 := by
    apply csSup_le
    · exact ⟨68, witness, witness_subset, registered_free witness_no_five, witness_card⟩
    · rintro _ ⟨s, inside, free, rfl⟩
      let t := s ∩ Finset.Icc 1 115
      have sub : t ⊆ Finset.Icc 1 115 := Finset.inter_subset_right
      have clean : (t : Set ℕ).IsAPOfLengthFree 5 := by
        intro p hp
        exact free p (fun _ hx => (Finset.mem_inter.mp (hp hx)).1)
      have earlier : t.card ≤ Set.IsAPOfLengthFree.maxCard 5 115 := by
        apply le_csSup
        · refine ⟨(Finset.Icc 1 115).card, ?_⟩
          rintro _ ⟨u, hu, _, rfl⟩
          exact Finset.card_le_card hu
        · exact ⟨t, sub, clean, rfl⟩
      have outside : s \ Finset.Icc 1 115 ⊆ {116, 117} := by
        intro x hx
        have hx' := Finset.mem_Icc.mp (inside (Finset.mem_sdiff.mp hx).1)
        have hn := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have small := Finset.card_le_card outside
      have pair : ({116,117} : Finset ℕ).card = 2 := by decide
      change (s ∩ Finset.Icc 1 115).card ≤ _ at earlier
      have tally := Finset.card_sdiff_add_card_inter s (Finset.Icc 1 115)
      omega
  have lower := lower_bound
  omega

#print axioms upper_given_115
#print axioms pins_given_115
#print axioms remaining_values
end FiveAP117
