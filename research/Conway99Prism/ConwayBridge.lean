import PrismTriangle
import FormalConjectures.Wikipedia.Conway99Graph

/-! The original two Conway predicates imply the strong-regularity parameters.
The matrix argument also appears in Left to Solve board note 58167. -/

namespace ConwayPrism
open Finset Matrix SimpleGraph
open scoped Matrix

private theorem adjacent_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hl : G.LocallyLinear)
    {a b : V} (hab : G.Adj a b) : Fintype.card (G.commonNeighbors a b) = 1 := by
  obtain ⟨s,hs,ha,hb⟩ := hl.2 hab
  have third : ∃ c ∈ s, c ≠ a ∧ c ≠ b := by
    by_contra! no
    have sub : s ⊆ {a,b} := by
      intro x hx
      by_cases he : x = a
      · simp [he]
      · simp [no x hx he]
    have bound := Finset.card_le_card sub
    rw [hs.card_eq] at bound
    simp [hab.ne] at bound
  obtain ⟨c,hc,hca,hcb⟩ := third
  have ac := hs.isClique ha hc hca.symm
  have bc := hs.isClique hb hc hcb.symm
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨c,ac,bc⟩, ?_⟩
  rintro ⟨u,hu⟩
  obtain ⟨au,bu⟩ := G.mem_commonNeighbors.mp hu
  let T (v : V) : Finset V := {a,b,v}
  have eqt : T u = T c := by
    by_contra hn
    have ss := hl.1 (show T u ∈ G.cliqueSet 3 from is3Clique_triple_iff.mpr ⟨hab,au,bu⟩)
      (show T c ∈ G.cliqueSet 3 from is3Clique_triple_iff.mpr ⟨hab,ac,bc⟩) hn
    exact hab.ne (ss (x := a) (by simp [T]) (y := b) (by simp [T]))
  have hu' : u ∈ T c := by rw [←eqt]; simp [T]
  exact Subtype.ext (by simpa [T,au.ne.symm,bu.ne.symm] using hu')

theorem parameters_of_original {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hsize : Fintype.card V = 99)
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G) :
    G.IsSRGWith 99 14 1 2 := by
  have h1 (i j : V) (h : G.Adj i j) := adjacent_count G hl h
  have h2 {i j : V} (ne : i ≠ j) (h : ¬G.Adj i j) : Fintype.card (G.commonNeighbors i j) = 2 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hn ne h
  let A := G.adjMatrix ℤ
  let D := Matrix.diagonal fun i => (G.degree i : ℤ) - 2
  let J := (ones : Matrix V V ℤ)
  have aa : A*A = D - A + 2 • J := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
    by_cases hij : i = j
    · subst j
      simp [A,D,J,ones,G.adjMatrix_mul_self_apply_self,adjMatrix_apply]
    · have co : (A*A) i j = (Fintype.card (G.commonNeighbors i j) : ℤ) := by
        change (G.adjMatrix ℤ * G.adjMatrix ℤ) i j = _
        rw [← pow_two, adjMatrix_pow_apply_eq_card_walk,
          @Fintype.card_congr _ _ (G.fintypeSetWalkLength i j 2) _ (G.walkLengthTwoEquivCommonNeighbors i j)]
      rw [co]
      by_cases h : G.Adj i j
      · simp [A,D,J,ones,Matrix.diagonal_apply_ne _ hij,adjMatrix_apply,h,h1 i j h]
      · simp [A,D,J,ones,Matrix.diagonal_apply_ne _ hij,adjMatrix_apply,h,h2 hij h]
  have reg (i j : V) : G.degree i = G.degree j := by
    have comm : A*(A*A)=(A*A)*A := (mul_assoc A A A).symm
    rw [aa] at comm
    simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc] at comm
    have q := congrArg (fun M : Matrix V V ℤ => M i j) comm
    have aj : (A*J) i j = (G.degree i : ℤ) := by simp [A,J,ones]
    have ja : (J*A) i j = (G.degree j : ℤ) := by simp [A,J,ones]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,aj,ja,D,
      Matrix.mul_diagonal,Matrix.diagonal_mul] at q
    by_cases ha : G.Adj i j <;> simp [A,adjMatrix_apply,ha] at q <;> omega
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := nonempty
  have sr : G.IsSRGWith 99 (G.degree v) 1 2 :=
    ⟨hsize, fun i => reg i v, h1, by intro i j ne h; exact h2 ne h⟩
  have eqp := sr.param_eq G (by decide)
  have lt := G.degree_lt_card_verts v
  rw [hsize] at lt
  have deg14 := (show ∀ k : Fin 99, k.val*(k.val-1-1) = (99-k.val-1)*2 → k.val=14
    by decide +kernel) ⟨G.degree v,lt⟩ eqp
  change G.degree v = 14 at deg14
  simpa only [deg14] using sr

/-- Conditional result directly from the two predicates in the question. -/
theorem original_far_hits_every_seven {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G)
    {color : N → Fin 3} (p : TrianglePrism G color) (z : Fin 60) (r : Fin 18) :
    ∃ i : N, i ∉ arc.toFinset ∧ G.Adj (nearLabel (shift r i)) (farVertex z) :=
  far_hits_every_seven (parameters_of_original G (by decide +kernel) hl hn) p z r

end ConwayPrism
