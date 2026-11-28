import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! A necessary condition for a six-neighbor column adjoining an induced 18-prism
in a strongly regular graph with Conway's parameters. All matrices use integers. -/

namespace ConwayPrism
open Matrix Finset SimpleGraph
open scoped Matrix

abbrev N := Fin 36
def prism (i j : N) : Bool :=
  decide ((i.val / 18 = j.val / 18 ∧
    ((i.val + 1) % 18 = j.val % 18 ∨ (j.val + 1) % 18 = i.val % 18)) ∨
    (i.val % 18 = j.val % 18 ∧ i.val / 18 ≠ j.val / 18))

def nearK : Matrix N N ℤ := fun i j =>
  (if i=j then 27 else 0) - (if prism i j then 9 else 0) + 1

def distance (i j : N) : ℕ :=
  let x := (i.val+18-j.val%18)%18
  min x (18-x)

private def sameWeights : List ℤ :=
  [874767,542194,311919,128842,-21801,-143966,-238713,-306326,-346881,-360398]
private def crossWeights : List ℤ :=
  [593863,466926,291751,123438,-23249,-144354,-238817,-306354,-346889,-360402]
def inverseNumerator : Matrix N N ℤ := fun i j =>
  ((if i.val/18 = j.val/18 then sameWeights else crossWeights)[distance i j]?).getD 0
def denominator : ℤ := 8757720

def ones {V : Type*} : Matrix V V ℤ := fun _ _ => 1
def kernelMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  27 • (1 : Matrix V V ℤ) - 9 • G.adjMatrix ℤ + ones

theorem kernel_psd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    (kernelMatrix G).PosSemidef := by
  classical
  let A := G.adjMatrix ℤ
  let J := (ones : Matrix V V ℤ)
  have comp : A + Gᶜ.adjMatrix ℤ = J - 1 := by
    ext i j
    by_cases he : i = j <;> by_cases ha : G.Adj i j <;>
      simp_all [A, J, ones, adjMatrix_apply, SimpleGraph.compl_adj]
  have base : A*A = 12 • (1 : Matrix V V ℤ) - A + 2 • J := by
    have hbase := h.matrix_eq (α:=ℤ)
    change A ^ 2 = _ at hbase
    rw [pow_two] at hbase
    rw [hbase]
    have hc : Gᶜ.adjMatrix ℤ = J - 1 - A := by rw [←comp]; abel
    rw [hc]
    change 14 • (1 : Matrix V V ℤ) + 1 • A + 2 • (J-1-A) = _
    abel
  have aj : A*J = 14 • J := by
    ext i j
    simp [A,J,ones,h.regular i]
  have ja : J*A = 14 • J := by
    ext i j
    simp [A,J,ones,h.regular j]
  have jj : J*J = 99 • J := by
    ext i j
    simp [J,ones,Matrix.mul_apply,h.card]
  let K := kernelMatrix G
  have kk : K*K = 63 • K := by
    change (27 • (1 : Matrix V V ℤ) - 9 • A + J) * _ = 63 • _
    change (27 • (1 : Matrix V V ℤ) - 9 • A + J) *
      (27 • (1 : Matrix V V ℤ) - 9 • A + J) = 63 • (27 • (1 : Matrix V V ℤ) - 9 • A + J)
    simp only [add_mul,sub_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      base,aj,ja,jj]
    abel
  have ks : Kᴴ = K := by
    ext i j
    simp only [K,kernelMatrix,Matrix.conjTranspose_apply,star_trivial,Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, adjMatrix_apply, ones,
      G.adj_comm j i, eq_comm (a:=j) (b:=i)]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (show K.IsHermitian from ks)
  intro z
  have kt : Kᵀ = K := (Matrix.conjTranspose_eq_transpose_of_trivial K).symm.trans ks
  have hn : 0 ≤ (K *ᵥ z) ⬝ᵥ (K *ᵥ z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Matrix.dotProduct_transpose_mulVec K z (K *ᵥ z),kt,Matrix.mulVec_mulVec,
    kk,Matrix.smul_mulVec,dotProduct_smul] at hn
  simp only [star_trivial]
  change 0 ≤ (63 : ℤ) * (z ⬝ᵥ (K *ᵥ z)) at hn
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem inverse_checked : nearK * inverseNumerator = denominator • (1 : Matrix N N ℤ) := by
  ext i j
  exact (show ∀ i j : N, (nearK*inverseNumerator) i j =
    (denominator • (1 : Matrix N N ℤ)) i j by decide +kernel) i j

/-- The bordered matrix for a vertex with the given incidences to the prism. -/
def border (b : N → ℤ) : Matrix (N ⊕ Unit) (N ⊕ Unit) ℤ :=
  Matrix.fromBlocks nearK (fun i _ => b i) (fun _ j => b j) (fun _ _ => 28)

theorem border_bound (b : N → ℤ) (h : (border b).PosSemidef) :
    b ⬝ᵥ (inverseNumerator *ᵥ b) ≤ 28 * denominator := by
  let u := inverseNumerator *ᵥ b
  let x : N ⊕ Unit → ℤ := Sum.elim u (fun _ => -denominator)
  have hu : nearK *ᵥ u = denominator • b := by
    rw [show u = _ from rfl, Matrix.mulVec_mulVec, inverse_checked, Matrix.smul_mulVec, Matrix.one_mulVec]
  have near : ∀ i : N, (border b *ᵥ x) (.inl i) = 0 := by
    intro i
    change (∑ j : N ⊕ Unit, border b (.inl i) j * x j) = 0
    rw [Fintype.sum_sum_type]
    change (nearK *ᵥ u) i + _ = 0
    rw [hu]
    rw [Fintype.sum_unique]
    change denominator * b i + b i * (-denominator) = 0
    ring
  have far : (border b *ᵥ x) (.inr ()) = b ⬝ᵥ u - 28*denominator := by
    change (∑ j : N ⊕ Unit, border b (.inr ()) j * x j) = _
    rw [Fintype.sum_sum_type]
    change b ⬝ᵥ u + _ = _
    rw [Fintype.sum_unique]
    change b ⬝ᵥ u + 28*(-denominator) = _
    ring
  have hx := h.dotProduct_mulVec_nonneg x
  change 0 ≤ ∑ i : N ⊕ Unit, star (x i) * (border b *ᵥ x) i at hx
  rw [Fintype.sum_sum_type] at hx
  simp only [near,mul_zero,Finset.sum_const_zero,Fintype.sum_unique,zero_add] at hx
  change 0 ≤ (-denominator) * (border b *ᵥ x) (.inr ()) at hx
  rw [far] at hx
  change b ⬝ᵥ u ≤ 28*denominator
  dsimp [denominator] at hx ⊢
  omega

def incidence (s : Finset N) (i : N) : ℤ := if i ∈ s then 1 else 0
def profile (s : Finset N) (i : N) : ℤ := 1-9*incidence s i

theorem neighborhood_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (label : N ↪ V) (z : V) (s : Finset N)
    (hz : ∀ i, label i ≠ z) (hnear : ∀ i j, G.Adj (label i) (label j) ↔ prism i j = true)
    (hfar : ∀ i, G.Adj (label i) z ↔ i ∈ s) :
    profile s ⬝ᵥ (inverseNumerator *ᵥ profile s) ≤ 28*denominator := by
  let e : N ⊕ Unit → V := Sum.elim label fun _ => z
  apply border_bound
  have he : (kernelMatrix G).submatrix e e = border (profile s) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (kernelMatrix G) (label i) (label j) = nearK i j
        simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
          adjMatrix_apply,ones,nearK,hnear,label.injective.eq_iff]
        split_ifs <;> norm_num
      | inr j =>
        change (kernelMatrix G) (label i) z = profile s i
        simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,
          Matrix.smul_apply,Matrix.one_apply,adjMatrix_apply,ones,hz,if_false,hfar,profile,incidence]
        split_ifs <;> norm_num
    | inr i =>
      cases j with
      | inl j =>
        change (kernelMatrix G) z (label j) = profile s j
        simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,
          Matrix.smul_apply,Matrix.one_apply,adjMatrix_apply,ones,Ne.symm (hz j),if_false,
          G.adj_comm z (label j),hfar,profile,incidence]
        split_ifs <;> norm_num
      | inr j =>
        change (kernelMatrix G) z z = 28
        simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
          adjMatrix_apply,ones,G.loopless.irrefl,ite_true,ite_false]
        norm_num
  exact he ▸ (kernel_psd G h).submatrix e

end ConwayPrism
