import PrismBWeight

/-! Deduce the exclusion of the signed-certificate row directly from the original graph conditions. -/
namespace ConwayPrism.BCover.Weight
open ConwayPrism ConwayPrism.BCover Matrix Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 12000

private def represents (G : SimpleGraph V99) (v : Fin 60) (r : List Nat) : Prop :=
  ∀ i : N, r.contains i.val = true ↔ G.Adj (nearLabel i) (farVertex v)

private theorem positive {G : SimpleGraph V99} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) {i j : N} (hne : i ≠ j) {v : Fin 60}
    (hi : G.Adj (nearLabel i) (farVertex v)) (hj : G.Adj (nearLabel j) (farVertex v)) :
    0 < quota i.val j.val := by
  rw [←far_pair_quota h p hne]
  exact Finset.card_pos.mpr ⟨v,by simp [hi,hj]⟩

private theorem pair_entry : ∀ (t : Fin 3) (i j : N), i < j → color i.val = t.val →
    color j.val = t.val → 0 < quota i.val j.val → (i.val,j.val) ∈ pairs t.val := by native_decide

private theorem pick_pair {G : SimpleGraph V99} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) (v : Fin 60) (t : Fin 3) :
    ∃ a ∈ pairs t.val, ∀ i : N, (i.val=a.1 ∨ i.val=a.2) ↔
        G.Adj (nearLabel i) (farVertex v) ∧ colorFin i=t := by
  let f := (farNeighbors G v).filter fun i => colorFin i = t
  obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp (two_per_color h p v t)
  have build (i j : N) (lt : i < j) (eq : f = {i,j}) :
      ∃ a ∈ pairs t.val, ∀ k : N, (k.val=a.1 ∨ k.val=a.2) ↔
        G.Adj (nearLabel k) (farVertex v) ∧ colorFin k=t := by
    have spec (k : N) : (k=i ∨ k=j) ↔ G.Adj (nearLabel k) (farVertex v) ∧ colorFin k=t := by
      have e : k ∈ ({i,j} : Finset N) ↔ k ∈ f := by rw [eq]
      simpa [f] using e
    have hi := (spec i).mp (Or.inl rfl)
    have hj := (spec j).mp (Or.inr rfl)
    refine ⟨(i.val,j.val),pair_entry t i j lt (congrArg Fin.val hi.2) (congrArg Fin.val hj.2)
      (positive h p (ne_of_lt lt) hi.1 hj.1),?_⟩
    intro k
    simpa only [Fin.val_inj] using spec k
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact build x y lt hxy
  · exact build y x gt (by simpa [Finset.pair_comm] using hxy)

private theorem represented {G : SimpleGraph V99} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) (v : Fin 60) :
    ∃ r, wellFormed r ∧ represents G v r := by
  obtain ⟨a,ha,sa⟩ := pick_pair h p v 0
  obtain ⟨b,hb,sb⟩ := pick_pair h p v 1
  obtain ⟨c,hc,sc⟩ := pick_pair h p v 2
  refine ⟨six a b c,⟨a,ha,b,hb,c,hc,rfl⟩,?_⟩
  intro i
  have e : (six a b c).contains i.val = true ↔
      (i.val=a.1 ∨ i.val=a.2) ∨ (i.val=b.1 ∨ i.val=b.2) ∨ (i.val=c.1 ∨ i.val=c.2) := by
    simp [six,or_assoc]
  rw [e,sa,sb,sc]
  have tri : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases tri (colorFin i) with h0 | h1 | h2 <;> simp [*]

private theorem in_range : ∀ (t : Fin 3) (a : Pair), a ∈ pairs t.val → a.1 < 36 ∧ a.2 < 36 := by
  intro t a ha
  unfold pairs at ha
  obtain ⟨i,hi,him⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp him
  exact ⟨List.mem_range.mp hi,List.mem_range.mp (List.mem_filter.mp hj).1⟩

private theorem row_range {r : List Nat} (h : wellFormed r) : ∀ i ∈ r, i < 36 := by
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := h
  have h₀ := in_range 0 a ha
  have h₁ := in_range 1 b hb
  have h₂ := in_range 2 c hc
  simp [six,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2]

private theorem row_ok {G : SimpleGraph V99} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) {v : Fin 60} {r : List Nat} (hr : wellFormed r)
    (rep : represents G v r) : quotasOK r = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  by_cases he : i=j
  · simp [he]
  · let a : N := ⟨i,row_range hr i hi⟩
    let b : N := ⟨j,row_range hr j hj⟩
    have q := positive h p (i := a) (j := b) (fun eq => he (congrArg Fin.val eq))
      ((rep a).mp (List.contains_iff_mem.mpr hi)) ((rep b).mp (List.contains_iff_mem.mpr hj))
    simpa [he] using q

private def site (z w : Fin 60) : V38 → V99
  | .inl i => nearLabel i
  | .inr false => farVertex z
  | .inr true => farVertex w

private theorem principal_block {G : SimpleGraph V99} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) {z w : Fin 60} (zw : z ≠ w) {r : List Nat}
    (hz : represents G z seed) (hw : represents G w r) (hn : ¬G.Adj (farVertex z) (farVertex w)) :
    (block r).PosSemidef := by
  have nfar (a b : Fin 60) (ne : a ≠ b) : farVertex a ≠ farVertex b := by simpa [farVertex] using ne
  have kn (i j : N) : kernelMatrix G (nearLabel i) (nearLabel j) = nearK i j := by
    simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      adjMatrix_apply,ones,nearK,p.nearNear,nearLabel.injective.eq_iff]
    split_ifs <;> norm_num
  have km (v : Fin 60) (s : List Nat) (rep : represents G v s) (i : N) :
      kernelMatrix G (nearLabel i) (farVertex v) = pr s i := by
    have ne : nearLabel i ≠ farVertex v := by intro e; cases e
    simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      adjMatrix_apply,ones,ne,if_false,←rep i,pr]
    split_ifs <;> norm_num
  have sym (a b : V99) : kernelMatrix G a b = kernelMatrix G b a := by
    simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      adjMatrix_apply,ones,G.adj_comm a b,eq_comm (a:=a) (b:=b)]
  have diag (a : V99) : kernelMatrix G a a = 28 := by
    simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      adjMatrix_apply,ones,G.loopless.irrefl,ite_true,ite_false]
    norm_num
  have separate : kernelMatrix G (farVertex z) (farVertex w) = 1 := by
    simp only [kernelMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      adjMatrix_apply,ones,nfar _ _ zw,hn,if_false]
    norm_num
  have eq : (kernelMatrix G).submatrix (site z w) (site z w) = block r := by
    ext a b
    rcases a with i | f <;> rcases b with j | g
    · exact kn i j
    · cases g
      · exact km _ _ hz _
      · exact km _ _ hw _
    · cases f
      · exact (sym _ _).trans (km _ _ hz _)
      · exact (sym _ _).trans (km _ _ hw _)
    · cases f <;> cases g
      · exact diag _
      · exact separate
      · exact (sym _ _).trans separate
      · exact diag _
  exact eq ▸ (kernel_psd G h).submatrix (site z w)

private theorem separated_at_eight {G : SimpleGraph V99} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) (p : TrianglePrism G colorFin) {z w : Fin 60}
    (hz : represents G z seed) (hw : G.Adj (nearLabel 8) (farVertex w)) :
    ¬ G.Adj (farVertex z) (farVertex w) := by
  intro edge
  have a := (hz 8).mp (by decide +kernel)
  have b := (hz 9).mp (by decide +kernel)
  have nine : nearLabel 9 ∈ G.commonNeighbors (nearLabel 8) (farVertex z) :=
    G.mem_commonNeighbors.mpr ⟨(p.nearNear 8 9).mpr (by decide +kernel),b.symm⟩
  have outside : farVertex w ∈ G.commonNeighbors (nearLabel 8) (farVertex z) :=
    G.mem_commonNeighbors.mpr ⟨hw,edge⟩
  have card := h.of_adj _ _ a
  rw [←Set.toFinset_card] at card
  obtain ⟨u,_,uniq⟩ := Finset.card_eq_one_iff_existsUnique.mp card
  have bad : nearLabel 9 = farVertex w :=
    (uniq _ (Set.mem_toFinset.mpr nine)).trans (uniq _ (Set.mem_toFinset.mpr outside)).symm
  cases bad

private theorem weight_indices : ∀ k : W, (weights[k.val]!).1 < (weights[k.val]!).2.1 ∧
    (weights[k.val]!).1 < 36 ∧ (weights[k.val]!).2.1 < 36 := by decide +kernel

/-- No far vertex has this six-neighborhood in any B-colored triangle-prism realization. -/
theorem seed_excluded_srg {G : SimpleGraph V99} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2)
    (p : TrianglePrism G colorFin) (z : Fin 60) :
    ¬ (∀ i : N, seed.contains i.val = true ↔ G.Adj (nearLabel i) (farVertex z)) := by
  intro seedRep
  choose r form rep using represented h p
  have counts (k : W) : (∑ v, hit (r v) (weights[k.val]!).1 (weights[k.val]!).2.1) =
      (quota (weights[k.val]!).1 (weights[k.val]!).2.1 : ℤ) := by
    let i : N := ⟨_,(weight_indices k).2.1⟩
    let j : N := ⟨_,(weight_indices k).2.2⟩
    have ne : i ≠ j := ne_of_lt (show i < j from (weight_indices k).1)
    have e (v : Fin 60) : hit (r v) i.val j.val =
        if G.Adj (nearLabel i) (farVertex v) ∧ G.Adj (nearLabel j) (farVertex v) then (1:ℤ) else 0 := by
      simp only [hit,Bool.and_eq_true,rep v i,rep v j]
    change (∑ v, hit (r v) i.val j.val) = (quota i.val j.val : ℤ)
    simp_rw [e]
    rw [Finset.sum_boole,far_pair_quota h p ne]
  have nonneg (v : Fin 60) : 0 ≤ score (r v) := by
    by_cases eq : z = v
    · subst v
      have bits (i : N) : (r z).contains i.val = seed.contains i.val :=
        Bool.eq_iff_iff.mpr ((rep z i).trans (seedRep i).symm)
      have sc : score (r z) = score seed := by
        apply Finset.sum_congr rfl
        intro k _
        have e := bits ⟨_,(weight_indices k).2.1⟩
        have f := bits ⟨_,(weight_indices k).2.2⟩
        simp [hit] at e f ⊢
        simp [e,f]
      rw [sc]
      decide +kernel
    · exact row_nonnegative (form v) (row_ok h p (form v) (rep v)) (fun hb =>
        principal_block h p eq seedRep (rep v) (separated_at_eight h p seedRep ((rep v 8).mp hb)))
  have total := Finset.sum_nonneg (s := Finset.univ) (fun v _ => nonneg v)
  rw [score_of_counts r counts] at total
  omega

theorem seed_excluded {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G)
    (p : TrianglePrism G colorFin) (z : Fin 60) :
    ¬ (∀ i : N, seed.contains i.val = true ↔ G.Adj (nearLabel i) (farVertex z)) :=
  seed_excluded_srg (parameters_of_original G (by decide +kernel) hl hn) p z

end ConwayPrism.BCover.Weight
