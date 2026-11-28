import PrismBSelection
import PrismBGeometry
import PrismBReplay

/-! The two-color choices alone are required to respect the two prism permutations.
An arbitrary subset of the sixty far vertices is allowed to meet color-1 vertex 2. -/

namespace ConwayPrism.BCover

/-- No selection of the orbit representatives meeting the base pair quotas has
a set of far neighbors at point 2 with the required counts, even if its
incidences are chosen independently of all other color-1 vertices. -/
theorem no_symmetric_projection_extension (x : List Item)
    (hx : Legal x realGroups) (hbase : Fills x firstQuota)
    (use : Nat → Bool) :
    ¬ (∀ i, observe use (layout (x.map Item.id)) i = thirdQuota.atBit i) := by
  intro counts
  rw [groups_checked] at hx
  have vx (o : Item) (hm : o ∈ x) : o.cost.Valid :=
    valid_of_mask (beq_iff_eq.mp (List.all_eq_true.mp masks_checked o (legal_mem hx hm)))
  have hc := complete hx first_valid vx hbase
  rw [classified] at hc
  obtain ⟨j,hj⟩ := pattern_mem _ hc
  have perm : (layout (x.map Item.id)).Perm (thirdTables[j.val]!) := by
    rw [hj]
    apply (List.mergeSort_perm _ (· ≤ ·)).symm.trans
    rw [rows_checked j]
    exact List.mergeSort_perm _ _
  let l := thirdTables[j.val]!
  have eqv (i : Nat) : observe use l i = thirdQuota.atBit i := by
    have he := (perm.filter use).countP_eq (fun m => m.testBit i)
    exact he.symm.trans (counts i)
  have hn := picked_solution l use third_valid eqv
  change _ ∈ solutions (prepare (binaryChoices (thirdTables[j.val]!))) thirdQuota at hn
  rw [all_blocked j] at hn
  exact List.not_mem_nil hn

end ConwayPrism.BCover

