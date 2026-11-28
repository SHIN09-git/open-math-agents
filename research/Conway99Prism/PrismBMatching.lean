import PrismBObstruction

/-! Express the orbit obstruction using the actual pair counts of the assigned rows.
The free input gives a color-2 partner to each of the twelve color-0 representatives. -/
namespace ConwayPrism.BCover

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def code (k : Fin 12) (t : Fin 60) := 60*k.val+t.val
private def entry (c : Nat) : Item := ⟨c, pack (coordinates.map (pointCounts (orbitOf c)))⟩
def assignmentCodes (t : Fin 12 → Fin 60) : List Nat :=
  (List.finRange 12).map fun k => code k (t k)
def assignedRows (t : Fin 12 → Fin 60) := layout (assignmentCodes t)

private theorem entry_eligible : ∀ (k : Fin 12) (t : Fin 60),
    (∀ p ∈ coordinates, pointCounts (orbitOf (code k t)) p ≤ quota p.1 p.2) →
    entry (code k t) ∈ realGroup k.val := by native_decide

private theorem digits_checked : ∀ (k : Fin 12) (t : Fin 60),
    (∀ p ∈ coordinates, pointCounts (orbitOf (code k t)) p ≤ quota p.1 p.2) →
    ∀ i : Fin 52, (entry (code k t)).cost.atBit i = pointCounts (orbitOf (code k t)) coordinates[i.val]! :=
  by native_decide

private theorem bounds_checked : ∀ (k : Fin 12) (t : Fin 60),
    (entry (code k t)).cost.one < 2^52 ∧ (entry (code k t)).cost.two < 2^52 := by native_decide

private theorem first_coordinates : ∀ i : Fin 52, coordinates[i.val]! ∈ coordinates ∧
    firstQuota.atBit i = quota (coordinates[i.val]!).1 (coordinates[i.val]!).2 := by decide +kernel
private theorem third_coordinates : ∀ i : Fin 36, thirdQuota.atBit i = targetAt i := by decide +kernel

private theorem high {a : Digits} {n i : Nat} (h : a.one < 2^n ∧ a.two < 2^n) (hi : n ≤ i) :
    a.atBit i = 0 := by
  have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
  simp [Digits.atBit, Nat.testBit_lt_two_pow (h.1.trans_le le), Nat.testBit_lt_two_pow (h.2.trans_le le)]

private theorem one_le_total {c : Nat} {cs : List Nat} (hc : c ∈ cs) (p : Pair) :
    pointCounts (orbitOf c) p ≤ pointCounts (layout cs) p := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · simp [layout,pointCounts,List.countP_append]
    · have h := ih hm
      change _ ≤ pointCounts (orbitOf a ++ layout cs) p
      calc
        _ ≤ pointCounts (layout cs) p := h
        _ ≤ pointCounts (orbitOf a) p + pointCounts (layout cs) p := by omega
        _ = _ := by simp [pointCounts,List.countP_append]

private theorem counts_sum (cs : List Nat) (p : Pair) :
    (cs.map (fun c => pointCounts (orbitOf c) p)).sum = pointCounts (layout cs) p := by
  induction cs with
  | nil => simp [layout,pointCounts]
  | cons a cs ih => simpa [layout,pointCounts,List.countP_append] using congrArg (pointCounts (orbitOf a) p + ·) ih

private theorem legal_map {α : Type} (l : List α) (f : α → Item) (g : α → List Item)
    (h : ∀ a, f a ∈ g a) : Legal (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact List.Forall₂.cons (h a) ih

/-- Freely choose any of 60 partner pairs at each of the twelve representative
pairs. If their orbits satisfy the base pair counts, no arbitrary choice of
far neighbors for point 2 can meet its mixed pair counts. -/
theorem no_invariant_matching (t : Fin 12 → Fin 60)
    (base : ∀ p ∈ coordinates, pointCounts (assignedRows t) p = quota p.1 p.2)
    (use : Nat → Bool) :
    ¬ (∀ i, observe use (assignedRows t) i = targetAt i) := by
  let cs := assignmentCodes t
  let x := cs.map entry
  have hm (k : Fin 12) : code k (t k) ∈ cs :=
    List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
  have fit (c) (hc : c ∈ cs) (p) (hp : p ∈ coordinates) :
      pointCounts (orbitOf c) p ≤ quota p.1 p.2 :=
    (one_le_total hc p).trans_eq (base p hp)
  have hgroups : (List.finRange 12).map (fun k => realGroup k.val) = realGroups := by native_decide
  have legal : Legal x realGroups := by
    rw [←hgroups]
    change Legal (((List.finRange 12).map fun k => code k (t k)).map entry) _
    rw [List.map_map]
    exact legal_map _ _ _ (fun k => entry_eligible k (t k) (fit _ (hm k)))
  have fills : Fills x firstQuota := by
    intro i
    change ((cs.map entry).map (fun o => o.cost.atBit i)).sum = _
    rw [List.map_map]
    by_cases hi : i < 52
    · let j : Fin 52 := ⟨i,hi⟩
      let p := coordinates[j.val]!
      have eqm : cs.map ((fun o => Item.cost o |>.atBit i) ∘ entry) =
          cs.map (fun c => pointCounts (orbitOf c) p) := by
        apply List.map_congr_left
        intro c hc
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp (show c ∈ assignmentCodes t from hc)
        exact digits_checked k (t k) (fit _ (hm k)) j
      rw [eqm, counts_sum, show pointCounts (layout cs) p = _ from base p (first_coordinates j).1]
      exact (first_coordinates j).2.symm
    · have hz : cs.map ((fun o => Item.cost o |>.atBit i) ∘ entry) = cs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro c hc
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp (show c ∈ assignmentCodes t from hc)
        exact high (bounds_checked k (t k)) (by omega)
      rw [hz, high (a := firstQuota) (n := 52) (by decide +kernel) (by omega)]
      simp
  have ids : x.map Item.id = cs := by simp [x,List.map_map,entry,Function.comp_def]
  intro all
  apply no_symmetric_projection_extension x legal fills use
  rw [ids]
  intro i
  rw [show observe use (layout cs) i = targetAt i from all i]
  by_cases hi : i < 36
  · exact (third_coordinates ⟨i,hi⟩).symm
  · rw [high (a := thirdQuota) (n := 36) (by decide +kernel) (by omega)]
    simp [targetAt,hi]

end ConwayPrism.BCover
