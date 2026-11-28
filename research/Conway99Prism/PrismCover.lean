import PrismArc

/-! Integer certificate for a strip of eleven columns of the 18-prism. -/

namespace ConwayPrism
open Matrix Finset SimpleGraph

def arc : List N :=
  [0,1,2,3,4,5,6,7,8,9,10,18,19,20,21,22,23,24,25,26,27,28]

private def increment (a : N) (s : Finset N) : ℤ :=
  inverseNumerator a a + 2 * ∑ j ∈ s, inverseNumerator a j

private theorem energy_insert (a : N) (s : Finset N) (ha : a ∉ s) :
    energy (insert a s) = energy s + increment a s := by
  have sym (j : N) : inverseNumerator j a = inverseNumerator a j := inv_sym j a
  simp only [energy,increment,Finset.sum_insert ha,Finset.sum_add_distrib,sym]
  ring

/-- Test all ways to add exactly k distinct remaining labels to the current selection. -/
private def test : List N → ℕ → Finset N → ℤ → Bool
  | [], k, _, v => if k=0 then decide (3329890 ≤ v) else true
  | _::_, 0, _, v => decide (3329890 ≤ v)
  | a::l, k+1, s, v =>
      test l k (insert a s) (v + increment a s) && test l (k+1) s v

private theorem test_sound (l : List N) (k : ℕ) (s t : Finset N)
    (d : Disjoint s t) (sub : t ⊆ l.toFinset) (ct : t.card = k)
    (ok : test l k s (energy s) = true) : 3329890 ≤ energy (s ∪ t) := by
  induction l generalizing k s t with
  | nil =>
    have he : t=∅ := by simpa using sub
    subst t
    simp_all [test]
  | cons a l ih =>
    cases k with
    | zero =>
      have he := Finset.card_eq_zero.mp ct
      subst t
      simpa [test] using ok
    | succ k =>
      simp only [test,Bool.and_eq_true] at ok
      by_cases h : a ∈ t
      · have ha : a ∉ s := fun hs => Finset.disjoint_left.mp d hs h
        have sub' : t.erase a ⊆ l.toFinset := by
          intro j hj
          obtain ⟨hne,hjt⟩ := Finset.mem_erase.mp hj
          simpa [hne] using sub hjt
        have dis : Disjoint (insert a s) (t.erase a) := by
          rw [Finset.disjoint_left]
          intro j hj ht
          obtain ⟨hne,hjt⟩ := Finset.mem_erase.mp ht
          exact Finset.disjoint_left.mp d ((Finset.mem_insert.mp hj).resolve_left hne) hjt
        have H := ih k (insert a s) (t.erase a) dis sub'
          (by rw [Finset.card_erase_of_mem h,ct]; omega)
          (by simpa only [energy_insert a s ha] using ok.1)
        have eq : insert a s ∪ t.erase a = s ∪ t := by
          ext j
          by_cases hh : j=a <;> simp_all
        rwa [eq] at H
      · apply ih (k+1) s t d _ ct ok.2
        intro j hj
        have hn : j ≠ a := by rintro rfl; exact h hj
        simpa [hn] using sub hj

private theorem split_test {a : N} {l : List N} {k : ℕ} {s : Finset N} {v : ℤ}
    (take : test l k (insert a s) (v+increment a s) = true)
    (skip : test l (k+1) s v = true) : test (a::l) (k+1) s v = true := by
  simp only [test,take,skip,Bool.and_self]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : test arc 6 ∅ 0 = true := by
  unfold arc
  apply split_test <;> apply split_test <;> apply split_test <;> apply split_test <;> decide +kernel

theorem eleven_column_lower_bound (s : Finset N) (hc : s.card = 6) (hs : s ⊆ arc.toFinset) :
    3329890 ≤ energy s := by
  have H := test_sound arc 6 ∅ s (by simp) hs hc (by simpa [energy] using checked)
  simpa using H

theorem eleven_column_minimum_attained :
    ∃ s : Finset N, s.card = 6 ∧ s ⊆ arc.toFinset ∧ energy s = 3329890 :=
  ⟨{0,3,10,18,24,28}, by decide +kernel⟩

theorem seven_column_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (label : N ↪ V) (z : V) (s : Finset N) (hc : s.card=6)
    (hz : ∀ i, label i ≠ z) (hnear : ∀ i j, G.Adj (label i) (label j) ↔ prism i j = true)
    (hfar : ∀ i, G.Adj (label i) z ↔ i ∈ s) : ¬ s ⊆ arc.toFinset := by
  intro inside
  have lo := eleven_column_lower_bound s hc inside
  have hi := six_neighbor_energy G h label z s hc hz hnear hfar
  omega

end ConwayPrism
