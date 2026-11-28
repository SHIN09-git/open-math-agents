import PrismBSelection

/-! Two arbitrary color-1 columns on each of 68 subgroup projections and one further explicit projection.
Only the mixed pair counts are assumed for the two columns. -/
namespace ConwayPrism.BCover.ProjectionPairs

set_option maxHeartbeats 0
set_option maxRecDepth 200000

abbrev Entry := List Nat × Nat × Nat × List Nat × List Nat

open Lean Elab Term in
elab "projectionTable%" : term => do
  let file : System.FilePath := ← getFileName
  let raw ← IO.FS.readFile (file.parent.getD "." / "b-projection-obstructions.json")
  let json ← ofExcept (Json.parse raw)
  let entries ← ofExcept json.getArr?
  let sample ← ofExcept (Json.parse (← IO.FS.readFile (file.parent.getD "." / "b-projection-example.json")))
  let entries := entries.push (← ofExcept (sample.getObjVal? "obstruction"))
  let mut out : Array Entry := #[]
  for c in entries do
    let rows ← ofExcept (c.getObjValAs? (List Nat) "rows")
    let z ← ofExcept (c.getObjValAs? Nat "z")
    let y ← ofExcept (c.getObjValAs? Nat "y")
    let az ← ofExcept (c.getObjValAs? (List Nat) "orderZ")
    let ay ← ofExcept (c.getObjValAs? (List Nat) "orderY")
    out := out.push (rows, z, y, az, ay)
  return toExpr out

def table : Array Entry := projectionTable%
def rows (j : Fin 69) := (table[j.val]!).1
def vertex (j : Fin 69) (second : Bool) : Nat :=
  if second then (table[j.val]!).2.2.1 else (table[j.val]!).2.1
def order (j : Fin 69) (second : Bool) : List Nat :=
  let e := table[j.val]!
  (if second then e.2.2.2.2 else e.2.2.2.1).map fun i => (rows j)[i]!
def target (z : Nat) := pack ((List.range 36).map fun i => if color i != 1 then quota i z else 0)
def choices (j : Fin 69) (b : Bool) := solutions (prepare (binaryChoices (order j b))) (target (vertex j b))
def intersection (rs a b : List Nat) := rs.countP fun m => decide (m ∈ a) && decide (m ∈ b)

def rotateRow (swap : Bool) (m : Nat) : Nat :=
  (List.range 36).foldl (fun s i => if m.testBit i then
    s ||| 2^(18*((i/18+swap.toNat)%2)+(i+3)%18) else s) 0

theorem table_size : table.size = 69 := by decide +kernel
theorem projection_data : ∀ j : Fin 69, checkProjection (rows j) = true ∧
    (rows j).all (fun m => m < 2^36 &&
      ((List.range 36).countP fun i => m.testBit i && color i == 0) == 2 &&
      ((List.range 36).countP fun i => m.testBit i && color i == 2) == 2 &&
      ((List.range 36).countP fun i => m.testBit i && color i == 1) == 0) = true ∧
    (∀ b : Bool, (rows j).any (fun m => !(rows j).contains (rotateRow b m)) = true) ∧
    vertex j false ≠ vertex j true ∧ (∀ b : Bool, color (vertex j b) = 1) := by native_decide
theorem mixed_targets : ∀ (j : Fin 69) (b : Bool) (i : Fin 36),
    (target (vertex j b)).atBit i = (if color i != 1 then quota i (vertex j b) else 0) := by native_decide
theorem unique_columns : ∀ (j : Fin 69) (b : Bool), (choices j b).length = 1 := by native_decide
private theorem sorted_orders : ∀ (j : Fin 69) (b : Bool),
    (rows j).mergeSort (· ≤ ·) = (order j b).mergeSort (· ≤ ·) := by native_decide
private theorem masks_nonzero : ∀ (j : Fin 69), 0 ∉ rows j := by native_decide
private theorem targets_valid : ∀ (j : Fin 69) (b : Bool),
    let t := target (vertex j b); t.two &&& t.one = t.two := by native_decide
private theorem conflict : ∀ (j : Fin 69),
    ((choices j false).all fun a => (choices j true).all fun b =>
        intersection (rows j) a b != quota (vertex j false) (vertex j true)) = true := by native_decide

private theorem perm_order (j : Fin 69) (b : Bool) : (rows j).Perm (order j b) := by
  apply (List.mergeSort_perm _ (· ≤ ·)).symm.trans
  rw [sorted_orders j b]
  exact List.mergeSort_perm _ _

private def ids (l : List Nat) (u : Nat → Bool) := (l.map (pick u)).map Item.id
private theorem contains_id {l : List Nat} {m : Nat} (hn : m ≠ 0) (hm : m ∈ l) (u : Nat → Bool) :
    decide (m ∈ ids l u) = u m := by
  cases h : u m with
  | false =>
    have no : m ∉ ids l u := fun mem => by simpa [h] using used_of_id hn mem
    simp [no]
  | true =>
    have yes : m ∈ ids l u := List.mem_map.mpr
      ⟨pick u m, List.mem_map.mpr ⟨m, hm, rfl⟩, by simp [pick, h]⟩
    simp [yes]

private theorem membership (j : Fin 69) (b : Bool) (u : Nat → Bool)
    (h : ∀ i, observe u (rows j) i = (target (vertex j b)).atBit i) :
    ids (order j b) u ∈ choices j b := by
  apply picked_solution _ _ (valid_of_mask (targets_valid j b))
  intro i
  have equal := ((perm_order j b).filter u).countP_eq (fun m : Nat => m.testBit i)
  exact equal.symm.trans (h i)

/-- For every listed projection, its two specified vertices cannot both meet their mutual
quota, even when each may choose its occurrences on the 60 far rows arbitrarily. -/
theorem incompatible (j : Fin 69) (u v : Nat → Bool)
    (hu : ∀ i, observe u (rows j) i = (target (vertex j false)).atBit i)
    (hv : ∀ i, observe v (rows j) i = (target (vertex j true)).atBit i) :
    (rows j).countP (fun m => u m && v m) ≠ quota (vertex j false) (vertex j true) := by
  have first := List.all_eq_true.mp (conflict j) _ (membership j false u hu)
  have result := List.all_eq_true.mp first _ (membership j true v hv)
  have eqv : intersection (rows j) (ids (order j false) u) (ids (order j true) v) =
      (rows j).countP (fun m => u m && v m) := by
    apply List.countP_congr
    intro m hm
    have nz : m ≠ 0 := fun h => masks_nonzero j (h ▸ hm)
    rw [contains_id nz ((perm_order j false).mem_iff.mp hm) u,
        contains_id nz ((perm_order j true).mem_iff.mp hm) v]
  simpa [eqv] using result

open Lean Elab Term in
elab "partialExample%" : term => do
  let file : System.FilePath := ← getFileName
  let raw ← IO.FS.readFile (file.parent.getD "." / "b-projection-example.json")
  let obj ← ofExcept (Json.parse raw)
  let rs ← ofExcept (obj.getObjValAs? (List (List Nat)) "partial_rows")
  return toExpr (rs.map fun row => row.foldl (fun (m i : Nat) => m ||| 2^i) 0)

def partialRows : List Nat := partialExample%
def keep02 (m : Nat) := (List.range 36).foldl
  (fun s i => if m.testBit i && color i != 1 then s ||| 2^i else s) 0
def placed (m : Nat) := (List.range 36).countP fun i => m.testBit i && color i == 1

/-- On the additional example, vertices 5 and 23 would have to share the row
with four-point set {0, 10, 12, 15}, although their remaining quota is zero. -/
theorem example_conflict : vertex 68 false = 5 ∧ vertex 68 true = 23 ∧ quota 5 23 = 0 ∧
    ((choices 68 false).all fun a => (choices 68 true).all fun b =>
      ((rows 68).filter (fun m => decide (m ∈ a) && decide (m ∈ b))) ==
        [2^0 + 2^10 + 2^12 + 2^15]) = true := by native_decide

/-- The partial rows project to entry 68 (zero-based) and respect every prism-pair
upper bound. Their fully assigned color-1 columns are 2, 5, 11 and 17. -/
theorem example_partial : partialRows.map keep02 = rows 68 ∧
    (partialRows.map placed).sum = 101 ∧
    (partialRows.countP (fun m => placed m == 2)) = 41 ∧
    (∀ m ∈ partialRows, placed m ≤ 2) ∧
    ((List.range 36).filter (fun z => color z == 1 &&
      partialRows.countP (fun m => m.testBit z) == 10)) = [2,5,11,17] ∧
    (∀ i j : Fin 36, i < j → pointCounts partialRows (i,j) ≤ quota i j) := by native_decide

end ConwayPrism.BCover.ProjectionPairs


