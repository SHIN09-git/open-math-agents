import PrismBFixedOverlap

/-! Overlap bounds for the two fresh 51-row packings. Each finite check reads
the same six-sets and integer weights as the accompanying Python verifier. -/
namespace ConwayPrism.BCover.Fresh51
open ConwayPrism ConwayPrism.BCover Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Lean Elab Term in
elab "freshTables%" : term => do
  let file : System.FilePath := ← getFileName
  let dir := file.parent.getD "."
  let read (path : System.FilePath) : TermElabM Json := do
    let s ← IO.FS.readFile path
    ofExcept (Json.parse s)
  let js ← read (dir / "b-fresh-overlap.json")
  let certs ← ofExcept ((js.getObjVal? "certificates").bind Json.getArr?)
  let mut out : Array (Array (Array Int) × Array Nat) := #[]
  for cert in certs do
    let path ← ofExcept ((cert.getObjVal? "packing").bind Json.getStr?)
    let weights ← ofExcept ((cert.getObjVal? "weights").bind (fromJson? (α := Array Int)))
    let rows ← ofExcept (fromJson? (α := Array (Array Nat)) (← read (dir / path)))
    let masks := rows.map fun row => row.foldl (fun n i => n + 2^i) 0
    let matrix := (Array.range 36).map fun i => (Array.range 36).map fun j =>
      if i < j then weights[i*(71-i)/2+j-i-1]! else 0
    out := out.push (matrix, masks)
  return toExpr out

def tables : Array (Array (Array ℤ) × Array Nat) := freshTables%
def weight (t : Fin 2) (i j : N) : ℤ :=
  if i < j then ((tables[t.val]!).1[i.val]!)[j.val]! else 0
def retained (t : Fin 2) (s : Finset N) : Bool := (tables[t.val]!).2.contains (Fixed44.mask s)
def scale (t : Fin 2) : ℤ := if t = 0 then 10000 else 500
def budget (t : Fin 2) : ℤ := if t = 0 then 309084 else 15870
def cap (t : Fin 2) : ℕ := if t = 0 then 30 else 31
def reward (t : Fin 2) (s : Finset N) : ℤ := if retained t s then scale t else 0
def value (t : Fin 2) (s : Finset N) : ℤ := ∑ i ∈ s, ∑ j ∈ s, weight t i j

private theorem pair_sets : ∀ c : Fin 3, (Fixed44.pairList c).toFinset = Fixed44.choices c := by
  decide +kernel
def rowCheck (t : Fin 2) : Bool := (Fixed44.pairList 0).all fun a => (Fixed44.pairList 1).all fun b =>
  (Fixed44.pairList 2).all fun c => let s := a ∪ b ∪ c; decide (reward t s ≤ value t s)
theorem every_row_checked : ∀ t : Fin 2, rowCheck t = true := by native_decide
theorem quota_budget : ∀ t : Fin 2, (∑ i : N, ∑ j : N, weight t i j * (quota i.val j.val : ℤ)) =
    budget t := by decide +kernel
theorem packing_sizes : ∀ t : Fin 2, (tables[t.val]!).2.toList.toFinset.card = 51 := by decide +kernel

private theorem reward_le (t : Fin 2) {s : Finset N}
    (two : ∀ c : Fin 3, (s.filter fun i => colorFin i = c).card = 2) : reward t s ≤ value t s := by
  let pieces (c : Fin 3) := s.filter fun i => colorFin i = c
  have member (c : Fin 3) : pieces c ∈ Fixed44.pairList c := by
    apply List.mem_toFinset.mp
    rw [pair_sets]
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,two c⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have glue : pieces 0 ∪ pieces 1 ∪ pieces 2 = s := by
    ext i
    have cases3 := (show ∀ c : Fin 3, c=0 ∨ c=1 ∨ c=2 by decide) (colorFin i)
    rcases cases3 with c | c | c <;> simp [pieces,c]
  have a := List.all_eq_true.mp (every_row_checked t) (pieces 0) (member 0)
  have b := List.all_eq_true.mp a (pieces 1) (member 1)
  have c := List.all_eq_true.mp b (pieces 2) (member 2)
  simpa [glue] using of_decide_eq_true c

private theorem expand (t : Fin 2) (s : Finset N) : value t s =
    ∑ i : N, ∑ j : N, if i ∈ s ∧ j ∈ s then weight t i j else 0 := by
  symm
  calc
    _ = ∑ i : N, if i ∈ s then (∑ j : N, if j ∈ s then weight t i j else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by simp [value,Finset.sum_ite_mem]

/-- The first packing can contribute at most 30 neighborhoods to a B graph.
The second can contribute at most 31. Neither assertion assumes symmetry. -/
theorem overlap_bound (t : Fin 2) {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G) (p : TrianglePrism G colorFin) :
    (univ.filter (fun z : Fin 60 => retained t (farNeighbors G z))).card ≤ cap t := by
  let s := farNeighbors G
  have h := parameters_of_original G (by decide +kernel) hl hn
  have gain (z : Fin 60) : reward t (s z) ≤ value t (s z) := reward_le t (two_per_color h p z)
  have charge (i j : N) : (∑ z : Fin 60, if i ∈ s z ∧ j ∈ s z then weight t i j else 0) =
      weight t i j * (quota i.val j.val : ℤ) := by
    by_cases ij : i < j
    · have cnt : (univ.filter (fun z : Fin 60 => i ∈ s z ∧ j ∈ s z)).card = quota i.val j.val := by
        simpa only [s,mem_farNeighbors] using far_pair_quota h p ij.ne
      rw [←Finset.sum_filter,Finset.sum_const,cnt,nsmul_eq_mul,mul_comm]
    · simp [weight,ij]
  have sumval : (∑ z : Fin 60, value t (s z)) = budget t := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : N, ∑ j : N, ∑ z : Fin 60, if i ∈ s z ∧ j ∈ s z then weight t i j else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = budget t := by simp_rw [charge]; exact quota_budget t
  have lower := Finset.sum_le_sum (s := (univ : Finset (Fin 60))) (fun z _ => gain z)
  rw [sumval] at lower
  simp only [reward,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at lower
  dsimp only [s] at lower
  fin_cases t <;> norm_num [scale,budget,cap] at lower ⊢ <;> omega

end ConwayPrism.BCover.Fresh51
