import PrismSpectral

/-! An exact integer energy bound and a seven-column covering condition. -/

namespace ConwayPrism
open Matrix Finset SimpleGraph
open scoped Matrix

def energy (s : Finset N) : ℤ := ∑ i ∈ s, ∑ j ∈ s, inverseNumerator i j

private theorem summation (s : Finset N) (f : N → ℤ) :
    (∑ i, f i * incidence s i) = ∑ i ∈ s, f i := by
  simp [incidence,Finset.sum_ite_mem]

theorem inv_sym (i j : N) : inverseNumerator i j = inverseNumerator j i := by
  have d := (show ∀ i j : Fin 36, distance i j = distance j i by decide +kernel) i j
  unfold inverseNumerator
  by_cases h : i.val/18 = j.val/18
  · rw [if_pos h, if_pos h.symm, d]
  · rw [if_neg h, if_neg (Ne.symm h), d]
private theorem row_sum : ∀ i : N, ∑ j, inverseNumerator i j = (243270 : ℤ) := by
  decide +kernel
private theorem col_sum (j : N) : ∑ i, inverseNumerator i j = (243270 : ℤ) := by
  calc
    _ = ∑ i, inverseNumerator j i := Finset.sum_congr rfl (fun i _ => inv_sym i j)
    _ = _ := row_sum j

theorem evaluate_energy (s : Finset N) (hc : s.card=6) :
    profile s ⬝ᵥ (inverseNumerator *ᵥ profile s) = 81 * energy s - 2*denominator := by
  let f (i : N) := ∑ j ∈ s, inverseNumerator i j
  have hrow (i : N) : (inverseNumerator *ᵥ profile s) i = 243270-9*f i := by
    change (∑ j, inverseNumerator i j * (1-9*incidence s j)) = _
    simp_rw [mul_sub,mul_one,show ∀ a b : ℤ, a*(9*b)=9*(a*b) by intros; ring]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,row_sum,summation]
  have hsum : ∑ i, f i = 6*243270 := by
    dsimp only [f]
    calc
      _ = ∑ j ∈ s, ∑ i : N, inverseNumerator i j :=
        Finset.sum_comm (f := fun i j : N => inverseNumerator i j)
      _ = _ := by simp [col_sum,hc]
  have hmask : (∑ i, incidence s i) = 6 := by
    simpa [hc] using summation s (fun _ => 1)
  change (∑ i, (1-9*incidence s i) * (inverseNumerator *ᵥ profile s) i) = _
  simp_rw [hrow,show ∀ a b : ℤ, (1-9*a)*(243270-9*b) =
    243270-9*b-2189430*(1*a)+81*(b*a) by intros; ring]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hsum,hmask,summation]
  simp [energy,f,denominator]
  ring

theorem six_neighbor_energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (label : N ↪ V) (z : V) (s : Finset N) (hc : s.card=6)
    (hz : ∀ i, label i ≠ z) (hnear : ∀ i j, G.Adj (label i) (label j) ↔ prism i j = true)
    (hfar : ∀ i, G.Adj (label i) z ↔ i ∈ s) : energy s ≤ 3243600 := by
  have H := neighborhood_bound G h label z s hz hnear hfar
  rw [evaluate_energy s hc] at H
  dsimp [denominator] at H
  omega

end ConwayPrism
