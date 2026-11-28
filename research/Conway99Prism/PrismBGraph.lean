import PrismBModel
import ConwayBridge

/-! Derive the pair quotas used in the finite B calculation from the original graph predicates. -/
namespace ConwayPrism.BCover
open ConwayPrism Finset SimpleGraph

def colorFin (i : N) : Fin 3 :=
  ⟨color i.val, (show ∀ j : N, color j.val < 3 by decide +kernel) i⟩

private theorem common_sum (G : SimpleGraph V99) [DecidableRel G.Adj] (a b : V99) :
    Fintype.card (G.commonNeighbors a b) =
      ∑ v : V99, if G.Adj a v ∧ G.Adj b v then (1 : Nat) else 0 := by
  rw [← Set.toFinset_card,Finset.sum_boole]
  congr 1
  ext v
  simp [mem_commonNeighbors]

private theorem sum_count (f : Nat → Bool) (n : Nat) :
    (∑ k : Fin n, if f k.val then (1 : Nat) else 0) = (List.range n).countP f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,List.range_succ,List.countP_append]
    change (∑ k : Fin n, if f k.val then 1 else 0) + _ = _
    rw [ih]
    cases h : f n <;> simp [h]

private theorem prism_sum (i j : N) :
    (∑ k : N, if prism i k && prism j k then (1 : Nat) else 0) =
      ((List.range 36).countP fun k => edge i.val k && edge j.val k) :=
  sum_count (fun k => edge i.val k && edge j.val k) 36

theorem far_pair_quota {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hs : G.IsSRGWith 99 14 1 2) (p : TrianglePrism G colorFin) {i j : N} (ne : i ≠ j) :
    (Finset.univ.filter (fun z : Fin 60 =>
      G.Adj (nearLabel i) (farVertex z) ∧ G.Adj (nearLabel j) (farVertex z))).card =
      quota i.val j.val := by
  let ai := nearLabel i
  let aj := nearLabel j
  have total : Fintype.card (G.commonNeighbors ai aj) = if prism i j then 1 else 2 := by
    by_cases h : prism i j = true
    · simpa [h] using hs.of_adj ai aj ((p.nearNear i j).mpr h)
    · simpa [h] using hs.of_not_adj (fun e => ne (nearLabel.injective e))
        (fun e => h ((p.nearNear i j).mp e))
  rw [common_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at total
  change (∑ t : Fin 3, if G.Adj ai (anchor t) ∧ G.Adj aj (anchor t) then 1 else 0) +
    ((∑ k : N, if G.Adj ai (nearLabel k) ∧ G.Adj aj (nearLabel k) then 1 else 0) +
    (∑ z : Fin 60, if G.Adj ai (farVertex z) ∧ G.Adj aj (farVertex z) then 1 else 0)) = _ at total
  have ax (t : Fin 3) (u : N) : G.Adj (nearLabel u) (anchor t) ↔ colorFin u = t :=
    (G.adj_comm _ _).trans (p.anchorNear t u)
  dsimp only [ai,aj] at total
  simp_rw [ax,p.nearNear] at total
  have anchor_count (a b : Fin 3) :
      (∑ t : Fin 3, if a=t ∧ b=t then (1 : Nat) else 0) = (if a=b then 1 else 0) :=
    (show ∀ a b : Fin 3, (∑ t : Fin 3, if a=t ∧ b=t then (1 : Nat) else 0) =
      (if a=b then 1 else 0) by decide +kernel) a b
  rw [anchor_count] at total
  simp_rw [←Bool.and_eq_true] at total
  rw [prism_sum,Finset.sum_boole] at total
  have ee : edge i.val j.val = prism i j := rfl
  have ec : colorFin i = colorFin j ↔ color i.val = color j.val := Fin.ext_iff
  unfold quota
  simp only [ee,←ec]
  rw [←total]
  simp only [Nat.cast_id]
  omega

theorem original_far_pair_quota {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G)
    (p : TrianglePrism G colorFin) {i j : N} (h : i ≠ j) :
    (Finset.univ.filter (fun z : Fin 60 =>
      G.Adj (nearLabel i) (farVertex z) ∧ G.Adj (nearLabel j) (farVertex z))).card =
      quota i.val j.val :=
  far_pair_quota (parameters_of_original G (by decide +kernel) hl hn) p h

end ConwayPrism.BCover

