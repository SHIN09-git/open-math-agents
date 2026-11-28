import FiveAP117

/-! The two local cardinality caps used in the residue-class enumeration.
Small hitting-set searches in this file run in Lean's kernel. -/
namespace FiveAP117.Fibres

def rows (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun d =>
    ((List.range (n+1)).filter fun a => 0 < d ∧ 0 < a ∧ a+4*d ≤ n).map
      fun a => [a,a+d,a+2*d,a+3*d,a+4*d]

def canHit (k : ℕ) (edges : List (List ℕ)) : Bool :=
  match edges with
  | [] => true
  | first :: rest =>
    match k with
    | 0 => false
    | m+1 => first.any fun x => canHit m (rest.filter fun edge => !(edge.contains x))

private theorem hit_complete {k : ℕ} {edges : List (List ℕ)} {holes : Finset ℕ}
    (budget : holes.card ≤ k) (hit : ∀ e ∈ edges, ∃ x ∈ e, x ∈ holes) : canHit k edges = true := by
  induction k generalizing holes edges with
  | zero =>
    cases edges with
    | nil => rfl
    | cons first rest =>
      obtain ⟨x, _, hx⟩ := hit first (by simp)
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
  | succ k ih =>
    cases edges with
    | nil => rfl
    | cons first rest =>
      obtain ⟨x,hx,hh⟩ := hit first (by simp)
      rw [canHit, List.any_eq_true]
      refine ⟨x,hx,ih (holes := holes.erase x) ?_ ?_⟩
      · have := Finset.card_erase_add_one hh
        omega
      · intro edge he
        obtain ⟨he',hn⟩ := List.mem_filter.mp he
        obtain ⟨z,hz,hole⟩ := hit edge (by simp [he'])
        refine ⟨z,hz,Finset.mem_erase.mpr ⟨?_,hole⟩⟩
        intro eq
        subst z
        simp [hz] at hn

private theorem every_row_hit {s : Finset ℕ} {n : ℕ} (free : NoFive s) :
    ∀ e ∈ rows n, ∃ x ∈ e, x ∈ Finset.Icc 1 n \ s := by
  intro e he
  obtain ⟨d,_,he⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have hc := (List.mem_filter.mp ha).2
  simp only [decide_eq_true_eq] at hc
  by_contra! no_hole
  have pick (x : ℕ) (hx : x ∈ [a,a+d,a+2*d,a+3*d,a+4*d]) (lo : 1 ≤ x) (hi : x ≤ n) : x ∈ s := by
    by_contra h
    exact no_hole x hx (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,h⟩)
  apply free a d hc.1
  all_goals apply pick <;> first | simp | omega

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem cap_from {s : Finset ℕ} {n : ℕ} (inside : s ⊆ Finset.Icc 1 n) (free : NoFive s)
    (test : canHit 6 (rows n) = false) : s.card + 7 ≤ n := by
  by_contra! h
  have eq : Finset.Icc 1 n ∩ s = s := Finset.inter_eq_right.mpr inside
  have hsize := Finset.card_sdiff_add_card_inter (Finset.Icc 1 n) s
  rw [eq, Nat.card_Icc] at hsize
  have bad := hit_complete (edges := rows n) (holes := Finset.Icc 1 n \ s)
    (k := 6) (by omega) (every_row_hit free)
  simp [test] at bad

theorem cap23 {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 23) (free : NoFive s) :
    s.card ≤ 16 := by
  have h := cap_from inside free (by decide +kernel)
  omega

theorem cap24 {s : Finset ℕ} (inside : s ⊆ Finset.Icc 1 24) (free : NoFive s) :
    s.card ≤ 17 := by
  have h := cap_from inside free (by decide +kernel)
  omega

/-- Sites r, r+5, ... expressed in coordinates 1 through n. -/
def fibre (s : Finset ℕ) (r n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun j => r + 5*(j-1) ∈ s)

theorem fibre_free {s : Finset ℕ} (free : NoFive s) (r n : ℕ) : NoFive (fibre s r n) := by
  intro a d hd h₀ h₁ h₂ h₃ h₄
  have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₀).1).1
  have selected {x : ℕ} (h : x ∈ fibre s r n) : r + 5*(x-1) ∈ s := (Finset.mem_filter.mp h).2
  apply free (r+5*(a-1)) (5*d) (by omega) (selected h₀)
  · convert selected h₁ using 1; omega
  · convert selected h₂ using 1; omega
  · convert selected h₃ using 1; omega
  · convert selected h₄ using 1; omega

theorem cap_short {s : Finset ℕ} (free : NoFive s) (r : ℕ) : (fibre s r 23).card ≤ 16 :=
  cap23 (Finset.filter_subset _ _) (fibre_free free r 23)
theorem cap_long {s : Finset ℕ} (free : NoFive s) (r : ℕ) : (fibre s r 24).card ≤ 17 :=
  cap24 (Finset.filter_subset _ _) (fibre_free free r 24)

#print axioms cap_short
#print axioms cap_long
end FiveAP117.Fibres
