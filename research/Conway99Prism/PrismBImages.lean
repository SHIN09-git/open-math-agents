import PrismBWeightGraph

/-! Transport the exclusion by the 24 relabelings of this seed. No invariance of the full graph is assumed. -/
namespace ConwayPrism.BCover.Weight
open ConwayPrism ConwayPrism.BCover SimpleGraph
set_option maxHeartbeats 0

def place (g : Fin 24) (i : N) : N := Fin.ofNat 36
  (18 * ((i.val/18 + g.val/12)%2) +
    ((if g.val/6%2 = 0 then i.val%18 else 19-i.val%18) + 3*(g.val%6))%18)
private def tint (g : Fin 24) (c : Fin 3) : Fin 3 :=
  if (g.val/12 + g.val%6)%2 = 0 then c else Fin.ofNat 3 (2-c.val)

private theorem geometry : ∀ g : Fin 24, Function.Bijective (place g) ∧
    Function.Bijective (tint g) ∧ (∀ i, colorFin (place g i) = tint g (colorFin i)) ∧
    (∀ i j, prism (place g i) (place g j) = prism i j) := by native_decide

def imageRow (g : Fin 24) : List Nat :=
  (seed.map fun n => (place g (Fin.ofNat 36 n)).val).mergeSort (· ≤ ·)
theorem twenty_four_distinct : ((List.finRange 24).map imageRow).eraseDups.length = 24 := by native_decide
private theorem image_bits : ∀ (g : Fin 24) (i : N),
    (imageRow g).contains (place g i).val = seed.contains i.val := by native_decide

private theorem transported {G : SimpleGraph V99} [DecidableRel G.Adj] (e : V99 ≃ V99)
    (h : G.IsSRGWith 99 14 1 2) : (G.comap e).IsSRGWith 99 14 1 2 := by
  have common (a b : V99) : Fintype.card ((G.comap e).commonNeighbors a b) =
      Fintype.card (G.commonNeighbors (e a) (e b)) := by
    apply Fintype.card_congr
    exact e.subtypeEquiv (fun _ => Iff.rfl)
  refine ⟨h.card,fun a => ?_, fun a b hab => (common a b).trans (h.of_adj _ _ hab), ?_⟩
  · exact ((SimpleGraph.Iso.comap e G).degree_eq a).symm.trans (h.regular (e a))
  · intro a b ne nonedge
    exact (common a b).trans (h.of_not_adj (fun eq => ne (e.injective eq)) nonedge)

/-- Every B realization omits each of these 24 labeled six-neighborhoods. -/
theorem twenty_four_excluded {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G)
    (p : TrianglePrism G colorFin) (g : Fin 24) (z : Fin 60) :
    ¬ (∀ i : N, (imageRow g).contains i.val = true ↔ G.Adj (nearLabel i) (farVertex z)) := by
  intro assumed
  obtain ⟨bij,colors,eqColor,eqPrism⟩ := geometry g
  let e := Equiv.sumCongr (Equiv.ofBijective _ colors)
    (Equiv.sumCongr (Equiv.ofBijective _ bij) (Equiv.refl (Fin 60)))
  have p' : TrianglePrism (G.comap e) colorFin := by
    constructor
    · intro t u ne
      exact p.triangle (tint g t) (tint g u) (fun eq => ne (colors.1 eq))
    · intro t i
      change G.Adj (anchor (tint g t)) (nearLabel (place g i)) ↔ _
      rw [p.anchorNear,eqColor,colors.1.eq_iff]
    · exact fun t v => p.anchorFar (tint g t) v
    · intro i j
      change G.Adj (nearLabel (place g i)) (nearLabel (place g j)) ↔ _
      rw [p.nearNear,eqPrism]
  apply seed_excluded_srg (transported e (parameters_of_original G (by decide +kernel) hl hn)) p' z
  intro i
  change seed.contains i.val = true ↔ G.Adj (nearLabel (place g i)) (farVertex z)
  rw [←image_bits g i]
  exact assumed (place g i)

end ConwayPrism.BCover.Weight
