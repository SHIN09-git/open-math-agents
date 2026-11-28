import PrismBFixed44

/-! A signed integer certificate bounding the overlap of any full B solution
with the given packing, even when its other neighborhoods change freely. -/
namespace ConwayPrism.BCover.Fixed44
open ConwayPrism ConwayPrism.BCover Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/- Elaborate the external JSON as kernel integer literals. Both verifiers
read the same table, and neither depends on the optimizer that suggested it. -/
open Lean Elab Term in
elab "fixed44Weights%" : term => do
  let file : System.FilePath := ← getFileName
  let raw ← IO.FS.readFile (file.parent.getD "." / "b-fixed44-weights.json")
  match (Json.parse raw).bind (fromJson? (α := Array (Array Int))) with
  | .ok m => return toExpr m
  | .error err => throwError "invalid fixed-44 integer weight table: {err}"

def weights : Array (Array ℤ) := fixed44Weights%
def weight (i j : N) : ℤ := if i < j then (weights[i.val]!)[j.val]! else 0
def value (s : Finset N) : ℤ := ∑ i ∈ s, ∑ j ∈ s, weight i j
def mask (s : Finset N) : Nat := ∑ i ∈ s, 2^i.val
def retained (s : Finset N) : Bool := rowMasks.contains (mask s)
def reward (s : Finset N) : ℤ := if retained s then 500 else 0

def choices (c : Fin 3) : Finset (Finset N) := ((univ : Finset N).filter (fun i => colorFin i=c)).powersetCard 2
def pairList (c : Fin 3) : List (Finset N) := (List.finRange 36).flatMap fun i =>
  ((List.finRange 36).filter (fun j => i < j && colorFin i == c && colorFin j == c)).map fun j => {i,j}
private theorem pair_sets : ∀ c : Fin 3, (pairList c).toFinset = choices c := by decide +kernel
def rowCheck : Bool := (pairList 0).all fun a => (pairList 1).all fun b =>
  (pairList 2).all fun c => let s := a ∪ b ∪ c; decide (reward s ≤ value s)

/-- All 66^3 choices are checked, including pairs that no solution could use. -/
theorem every_row_checked : rowCheck = true := by native_decide
theorem quota_budget : (∑ i : N, ∑ j : N, weight i j * (quota i.val j.val : ℤ)) = 14419 := by decide +kernel
theorem original_masks : ∀ k : Fin 44, mask (univ.filter fun i => present k i) = rowMasks[k.val]! :=
  by decide +kernel

private theorem reward_le {s : Finset N} (two : ∀ c : Fin 3, (s.filter fun i => colorFin i=c).card = 2) :
    reward s ≤ value s := by
  let pieces (c : Fin 3) := s.filter fun i => colorFin i=c
  have member (c : Fin 3) : pieces c ∈ pairList c := by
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
  have a := List.all_eq_true.mp every_row_checked (pieces 0) (member 0)
  have b := List.all_eq_true.mp a (pieces 1) (member 1)
  have c := List.all_eq_true.mp b (pieces 2) (member 2)
  simpa [glue] using of_decide_eq_true c

private theorem expand (s : Finset N) : value s =
    ∑ i : N, ∑ j : N, if i ∈ s ∧ j ∈ s then weight i j else 0 := by
  symm
  calc
    _ = ∑ i : N, if i ∈ s then (∑ j : N, if j ∈ s then weight i j else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by simp [value,Finset.sum_ite_mem]

/-- Any graph satisfying the original problem and the B-colored prism data
realizes at most 28 of the listed 44 neighborhoods among its 60 far vertices. -/
theorem at_most_twenty_eight {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G) (p : TrianglePrism G colorFin) :
    (univ.filter (fun z : Fin 60 => retained (farNeighbors G z))).card ≤ 28 := by
  let s := farNeighbors G
  have h := parameters_of_original G (by decide +kernel) hl hn
  have gain (z : Fin 60) : reward (s z) ≤ value (s z) := reward_le (two_per_color h p z)
  have charge (i j : N) : (∑ z : Fin 60, if i ∈ s z ∧ j ∈ s z then weight i j else 0) =
      weight i j * (quota i.val j.val : ℤ) := by
    by_cases ij : i < j
    · have cnt : (univ.filter (fun z : Fin 60 => i ∈ s z ∧ j ∈ s z)).card = quota i.val j.val := by
        simpa only [s,mem_farNeighbors] using far_pair_quota h p ij.ne
      rw [←Finset.sum_filter,Finset.sum_const,cnt,nsmul_eq_mul,mul_comm]
    · simp [weight,ij]
  have sumval : (∑ z : Fin 60, value (s z)) = 14419 := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : N, ∑ j : N, ∑ z : Fin 60, if i ∈ s z ∧ j ∈ s z then weight i j else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = 14419 := by simp_rw [charge]; exact quota_budget
  have lower := Finset.sum_le_sum (s := (univ : Finset (Fin 60))) (fun z _ => gain z)
  rw [sumval] at lower
  simp only [reward,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at lower
  dsimp only [s] at lower
  omega

end ConwayPrism.BCover.Fixed44
