import PrismCover

/-! Apply the prism obstruction to every one of the sixty remaining vertices,
for every translated seven-column interval, with the six incidences derived
from the common-neighbor axiom. -/

namespace ConwayPrism
open Finset SimpleGraph

abbrev V99 := Fin 3 ⊕ (N ⊕ Fin 60)
def anchor (t : Fin 3) : V99 := .inl t
def nearLabel : N ↪ V99 := ⟨fun i => .inr (.inl i), by intro i j h; simpa using h⟩
def farVertex (z : Fin 60) : V99 := .inr (.inr z)

structure TrianglePrism (G : SimpleGraph V99) (color : N → Fin 3) : Prop where
  triangle : ∀ t u, t ≠ u → G.Adj (anchor t) (anchor u)
  anchorNear : ∀ t i, G.Adj (anchor t) (nearLabel i) ↔ color i = t
  anchorFar : ∀ t z, ¬ G.Adj (anchor t) (farVertex z)
  nearNear : ∀ i j, G.Adj (nearLabel i) (nearLabel j) ↔ prism i j = true

def farNeighbors (G : SimpleGraph V99) [DecidableRel G.Adj] (z : Fin 60) : Finset N :=
  univ.filter fun i => G.Adj (nearLabel i) (farVertex z)

@[simp] theorem mem_farNeighbors {G : SimpleGraph V99} [DecidableRel G.Adj]
    {z : Fin 60} {i : N} : i ∈ farNeighbors G z ↔ G.Adj (nearLabel i) (farVertex z) := by
  simp [farNeighbors]

theorem two_per_color {G : SimpleGraph V99} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) {color : N → Fin 3} (p : TrianglePrism G color)
    (z : Fin 60) (t : Fin 3) :
    ((farNeighbors G z).filter fun i => color i = t).card = 2 := by
  let q := (farNeighbors G z).filter fun i => color i = t
  let f (i : {i // i ∈ q}) : G.commonNeighbors (anchor t) (farVertex z) :=
    ⟨nearLabel i.val, (p.anchorNear t _).mpr (mem_filter.mp i.prop).2,
      (mem_farNeighbors.mp (mem_filter.mp i.prop).1).symm⟩
  have inj : Function.Injective f := by
    intro i j he
    exact Subtype.ext (nearLabel.injective (congrArg Subtype.val he))
  have sur : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨ha,hz⟩ := G.mem_commonNeighbors.mp hv
    rcases v with u | i
    · exact (p.anchorFar u z hz.symm).elim
    · rcases i with i | w
      · exact ⟨⟨i, mem_filter.mpr ⟨mem_farNeighbors.mpr hz.symm, (p.anchorNear t i).mp ha⟩⟩, rfl⟩
      · exact (p.anchorFar t w ha).elim
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  exact (Fintype.card_coe q).symm.trans (hc.trans (h.of_not_adj (by simp [anchor,farVertex]) (p.anchorFar t z)))

theorem six_per_far {G : SimpleGraph V99} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) {color : N → Fin 3} (p : TrianglePrism G color)
    (z : Fin 60) : (farNeighbors G z).card = 6 := by
  rw [Finset.card_eq_sum_card_fiberwise (s := farNeighbors G z) (f := color)
    (t := (univ : Finset (Fin 3))) (by simp)]
  simp [two_per_color h p z]

def shift (r : Fin 18) (i : N) : N :=
  ⟨18*(i.val/18) + (i.val%18 + r.val)%18, by have := i.isLt; omega⟩

private def back (r : Fin 18) : Fin 18 := ⟨(18-r.val)%18, by omega⟩

def rotation (r : Fin 18) : N ≃ N where
  toFun := shift r
  invFun := shift (back r)
  left_inv := (show ∀ r : Fin 18, ∀ i : N, shift (back r) (shift r i) = i by decide +kernel) r
  right_inv := (show ∀ r : Fin 18, ∀ i : N, shift r (shift (back r) i) = i by decide +kernel) r

set_option maxHeartbeats 0 in
private theorem rotate_prism : ∀ r : Fin 18, ∀ i j : N,
    prism (shift r i) (shift r j) = prism i j := by decide +kernel

theorem far_hits_every_seven {G : SimpleGraph V99} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) {color : N → Fin 3} (p : TrianglePrism G color)
    (z : Fin 60) (r : Fin 18) :
    ∃ i : N, i ∉ arc.toFinset ∧ G.Adj (nearLabel (shift r i)) (farVertex z) := by
  let e := rotation r
  let s := (farNeighbors G z).map e.symm.toEmbedding
  let lab := e.toEmbedding.trans nearLabel
  have hm (i : N) : i ∈ s ↔ G.Adj (nearLabel (shift r i)) (farVertex z) := by
    change i ∈ (farNeighbors G z).map e.symm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    exact mem_farNeighbors
  have hn := seven_column_cover G h lab (farVertex z) s
    (by simpa only [s, Finset.card_map] using six_per_far h p z)
    (by intro i he; change (Sum.inr (Sum.inl (e i)) : V99) = Sum.inr (Sum.inr z) at he; cases he)
    (fun i j => (p.nearNear (shift r i) (shift r j)).trans (by rw [rotate_prism]))
    (fun i => (hm i).symm)
  by_contra! no
  exact hn fun i hi => by_contra (fun outside => no i outside ((hm i).mp hi))

end ConwayPrism
