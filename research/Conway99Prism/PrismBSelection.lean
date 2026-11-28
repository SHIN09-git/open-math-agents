import PrismBModel

/-! Relate an arbitrary choice of far vertices to the binary exact-cover search. -/

namespace ConwayPrism.BCover

def pick (use : Nat → Bool) (m : Nat) : Item :=
  if use m then ⟨m,⟨m,0⟩⟩ else ⟨0,⟨0,0⟩⟩

theorem picks_legal (use : Nat → Bool) (l : List Nat) :
    Legal (l.map (pick use)) (binaryChoices l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    apply List.Forall₂.cons _ ih
    cases h : use a <;> simp [pick,h]

theorem pick_counts (use : Nat → Bool) (l : List Nat) (i : Nat) :
    ((l.map (pick use)).map (fun o => o.cost.atBit i)).sum = observe use l i := by
  induction l with
  | nil => simp [observe]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases h : use a <;> cases hb : a.testBit i <;>
      simp [pick,observe,Digits.atBit,h,hb,Nat.add_comm]

theorem picked_solution (l : List Nat) (use : Nat → Bool) {target : Digits} (vt : target.Valid)
    (counts : ∀ i, observe use l i = target.atBit i) :
    (l.map (pick use)).map Item.id ∈ solutions (prepare (binaryChoices l)) target := by
  have valid (o : Item) (ho : o ∈ l.map (pick use)) : o.cost.Valid := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ho
    cases h : use a <;> apply valid_of_mask <;> simp [pick,h]
  exact complete (picks_legal use l) vt valid (fun i => (pick_counts use l i).trans (counts i))

theorem used_of_id {l : List Nat} {use : Nat → Bool} {m : Nat} (hn : m ≠ 0)
    (hm : m ∈ (l.map (pick use)).map Item.id) : use m = true := by
  obtain ⟨o,ho,he⟩ := List.mem_map.mp hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ho
  cases h : use a with
  | false => simp [pick,h,hn.symm] at he
  | true =>
    have e : a = m := by simpa [pick,h] using he
    rwa [←e]

end ConwayPrism.BCover

