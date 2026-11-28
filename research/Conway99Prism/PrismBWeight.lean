import PrismBGraph

/-! A signed pair-count certificate excluding a specified six-neighborhood.
The negative quadratic forms are checked on the 38 actual labeled vertices. -/
namespace ConwayPrism.BCover.Weight
open ConwayPrism ConwayPrism.BCover Matrix Finset SimpleGraph
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def seed : List Nat := [0,8,9,11,21,31]
def weights : Array (Nat × Nat × ℤ) := #[
  (0,8,1),(6,8,1),(7,8,2),(8,12,-2),(8,13,-2),(8,14,1),(8,21,1),
  (8,24,1),(8,28,-1),(8,29,-1),(8,30,-2),(8,32,1),(13,31,2)]
abbrev W := Fin 13
def hit (r : List Nat) (i j : Nat) : ℤ := if r.contains i && r.contains j then 1 else 0
def score (r : List Nat) : ℤ := ∑ k : W, let (i,j,w) := weights[k.val]!; w * hit r i j
def remainder (k : W) : ℤ :=
  let (i,j,_) := weights[k.val]!
  (quota i j : ℤ) - hit seed i j
def six (a b c : Pair) := [a.1,a.2,b.1,b.2,c.1,c.2]
def wellFormed (r : List Nat) : Prop :=
  ∃ a ∈ pairs 0, ∃ b ∈ pairs 1, ∃ c ∈ pairs 2, r = six a b c
def quotasOK (r : List Nat) : Bool :=
  r.all fun i => r.all fun j => i == j || 0 < quota i j

abbrev V38 := N ⊕ Bool
def pr (r : List Nat) (i : N) : ℤ := if r.contains i.val then -8 else 1
def block (r : List Nat) : Matrix V38 V38 ℤ
  | .inl i,.inl j => nearK i j
  | .inl i,.inr false | .inr false,.inl i => pr seed i
  | .inl i,.inr true | .inr true,.inl i => pr r i
  | .inr b,.inr c => if b=c then 28 else 1

private def Utab : Array (Array ℤ) := ((List.finRange 36).map fun i =>
  ((List.finRange 36).map fun j => inverseNumerator i j).toArray).toArray
private def against (r : List Nat) (i : Nat) : ℤ :=
  (r.map fun j => (Utab[i]!)[j]!).sum
private def pot (r : List Nat) (i : Nat) : ℤ := 243270-9*against r i
private def testData (r : List Nat) : Array ℤ :=
  let a : ℤ := (seed.map (against r)).sum - 324360
  let b : ℤ := 3716
  (((List.range 36).map fun i => a*pot seed i + b*pot r i).toArray.push (-denominator*a)).push (-denominator*b)
private def vector (v : Array ℤ) : V38 → ℤ
  | .inl i => v[i.val]!
  | .inr false => v[36]!
  | .inr true => v[37]!
def value (r : List Nat) : ℤ :=
  let v := vector (testData r)
  v ⬝ᵥ ((block r) *ᵥ v)

/-- Directly evaluate a negative quadratic form for every negative-score row
that satisfies the within-row pair quotas. No list of prefiltered rows is trusted. -/
theorem all_negative : ∀ a ∈ pairs 0, ∀ b ∈ pairs 1, ∀ c ∈ pairs 2,
    let r := six a b c
    score r < 0 → quotasOK r = true → r.contains 8 = true ∧ value r < 0 := by native_decide

theorem residual_score : (∑ k : W, (weights[k.val]!).2.2 * remainder k) = -4 := by decide +kernel

theorem full_score : (∑ k : W, (weights[k.val]!).2.2 *
    (quota (weights[k.val]!).1 (weights[k.val]!).2.1 : ℤ)) = -2 := by decide +kernel

theorem score_of_counts {V : Type*} [Fintype V] (r : V → List Nat)
    (counts : ∀ k : W, (∑ v, hit (r v) (weights[k.val]!).1 (weights[k.val]!).2.1) =
      (quota (weights[k.val]!).1 (weights[k.val]!).2.1 : ℤ)) :
    (∑ v, score (r v)) = -2 := by
  unfold score
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,counts,full_score]

theorem row_nonnegative {r : List Nat} (hr : wellFormed r) (hq : quotasOK r = true)
    (hb : r.contains 8 = true → (block r).PosSemidef) : 0 ≤ score r := by
  by_contra! negative
  obtain ⟨a,ha,b,hb',c,hc,rfl⟩ := hr
  obtain ⟨contains8,neg⟩ := all_negative a ha b hb' c hc negative hq
  have h := (hb contains8).dotProduct_mulVec_nonneg (vector (testData (six a b c)))
  have nonneg : 0 ≤ value (six a b c) := by simpa [value,star_trivial] using h
  exact (not_lt_of_ge nonneg) neg

/-- The remaining 59 rows of any putative solution cannot meet the original pair counts. -/
theorem no_completion {V : Type*} [Fintype V] (r : V → List Nat)
    (formed : ∀ v, wellFormed (r v)) (ok : ∀ v, quotasOK (r v) = true)
    (hb : ∀ v, (r v).contains 8 = true → (block (r v)).PosSemidef)
    (counts : ∀ k : W, (∑ v, hit (r v) (weights[k.val]!).1 (weights[k.val]!).2.1) = remainder k) :
    False := by
  have nonneg : 0 ≤ ∑ v, score (r v) := Finset.sum_nonneg fun v _ => row_nonnegative (formed v) (ok v) (hb v)
  unfold score at nonneg
  rw [Finset.sum_comm] at nonneg
  simp only [←Finset.mul_sum,counts,residual_score] at nonneg
  omega

end ConwayPrism.BCover.Weight
