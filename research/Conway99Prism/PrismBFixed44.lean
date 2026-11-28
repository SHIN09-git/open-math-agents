import PrismBGraph

/-! A fixed 44-row B packing admits no further six-neighborhood, even before
the three color counts or the edges among the far vertices are tested. -/
namespace ConwayPrism.BCover.Fixed44
open ConwayPrism ConwayPrism.BCover Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Bit i records the presence of near vertex i. The verifier also matches
these masks in order against the published b-six-packing.json. -/
def rowMasks : Array Nat := #[
  9733013512,71853056,1074823553,19604701440,8875409668,268779680,12618754,17737712132,
  17247508496,43100669968,17247044676,35467038754,545333762,36775936,4311812162,134498376,
  140561,36507223174,310394889,2290360324,5507186692,77893632,17348706320,34646040576,
  4867752064,152208,1217003648,19329452576,11275337808,604012617,9663676965,21508391969,
  671645730,12884902666,18270404866,4296544832,35435594816,36511449408,34897141896,302157828,
  8591250464,6595674112,2488336384,8628340736]
def present (k : Fin 44) (i : N) : Bool := (rowMasks[k.val]!).testBit i.val
def used (i j : N) : Finset (Fin 44) := univ.filter fun k => present k i && present k j

/-- The unused pair quotas, stored as the neighbor masks of the 36 labeled points. -/
def residualMasks : Array Nat := #[
  7213505040,2518827024,33618136,58410089892,40605426087,2620105048,1343103524,32225987612,
  544028728,34543689793,13181780104,2147778957,38818349325,25887638396,560497159,8726268596,
  682234297,2974885482,57516501841,13172293984,18413127297,35182462755,40299287441,65516148361,
  616199177,45705339398,50650685491,34427998761,40268072058,27169079569,18066178128,100796587,
  34708657305,646489216,35980058760,21993099800]
def available (i j : N) : Bool := (residualMasks[i.val]!).testBit j.val

theorem table_exact : ∀ i j : N, available i j = true ↔
    i ≠ j ∧ (used i j).card < quota i.val j.val := by
  intro i
  fin_cases i <;> decide +kernel

/-- A short obstruction to completing the packing. The pair needs two far
neighbors, one has already been used, and there is no possible third near point. -/
theorem pair_19_33 : quota 19 33 = 2 ∧ (used 19 33).card = 1 ∧
    (∀ i : N, ¬ (available 19 i = true ∧ available 33 i = true)) := by decide +kernel

def cliques : Nat → List N → List (List N)
  | 0, _ => [[]]
  | n+1, cs => cs.flatMap fun a =>
    (cliques n (cs.filter fun b => a < b && available a b)).map (a :: ·)

private theorem listed {r cs : List N}
    (pw : r.Pairwise (fun a b => a < b ∧ available a b = true))
    (sub : ∀ a ∈ r, a ∈ cs) : r ∈ cliques r.length cs := by
  induction r generalizing cs with
  | nil => simp [cliques]
  | cons a r ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pw
    simp only [List.length_cons,cliques,List.mem_flatMap,List.mem_map]
    refine ⟨a,sub _ (by simp),r,ih rest ?_,rfl⟩
    intro b hb
    obtain ⟨lt,ok⟩ := first b hb
    exact List.mem_filter.mpr ⟨sub b (by simp [hb]),by simp [lt,ok]⟩

def allCliques (n : Nat) := cliques n (List.finRange 36)
theorem clique_census :
    ((List.range 7).map fun n => (allCliques n).length) = [1,36,219,311,118,11,0] := by
  decide +kernel

private theorem empty_six : allCliques 6 = [] := by
  have h := congrArg (fun ns : List Nat => ns[6]!) clique_census
  exact List.length_eq_zero_iff.mp (show (allCliques 6).length = 0 from h)

/-- There is no 45th row even if it is allowed to be any six distinct near vertices. -/
theorem no_forty_fifth (s : Finset N) (size : s.card = 6)
    (room : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (used i j).card < quota i.val j.val) : False := by
  let r := s.sort (· ≤ ·)
  have pw : r.Pairwise (fun i j => i < j ∧ available i j = true) := by
    apply List.Pairwise.imp_of_mem _ s.sortedLT_sort.pairwise
    intro a b ha hb hlt
    exact ⟨hlt,(table_exact _ _).mpr ⟨hlt.ne,room a (by simpa [r] using ha) b (by simpa [r] using hb) hlt.ne⟩⟩
  have mem := listed pw (cs := List.finRange 36) (by intros; apply List.mem_finRange)
  have n : r.length = 6 := by simpa [r] using size
  change r ∈ allCliques r.length at mem
  rw [n,empty_six] at mem
  exact List.not_mem_nil mem

/-- The 44 specified rows cannot all occur in any graph with the original
Conway conditions and the B triangle-prism. The far vertices may be relabeled arbitrarily. -/
theorem fixed_packing_excluded {G : SimpleGraph V99} [DecidableRel G.Adj]
    (hl : G.LocallyLinear) (hn : Conway99Graph.NonEdgesAreDiagonals G)
    (p : TrianglePrism G colorFin) (f : Fin 44 ↪ Fin 60) :
    ¬ (∀ k i, present k i = true ↔ G.Adj (nearLabel i) (farVertex (f k))) := by
  intro fixed
  have small : ((univ : Finset (Fin 44)).map f).card < (univ : Finset (Fin 60)).card := by simp
  obtain ⟨w,_,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have h := parameters_of_original G (by decide +kernel) hl hn
  apply no_forty_fifth (farNeighbors G w) (six_per_far h p w)
  intro i hi j hj ne
  let old := (used i j).map f
  let total := (univ : Finset (Fin 60)).filter fun v =>
    G.Adj (nearLabel i) (farVertex v) ∧ G.Adj (nearLabel j) (farVertex v)
  have fresh : w ∉ old := by
    intro hw
    obtain ⟨k,_,eq⟩ := Finset.mem_map.mp hw
    exact outside (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,eq⟩)
  have subset : insert w old ⊆ total := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hv with rfl | prior
    · exact ⟨mem_farNeighbors.mp hi,mem_farNeighbors.mp hj⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp prior
      have bits : present k i = true ∧ present k j = true := by
        simpa only [used,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true] using hk
      exact ⟨(fixed k i).mp bits.1,(fixed k j).mp bits.2⟩
  have bound := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem fresh,show old.card = (used i j).card from Finset.card_map _] at bound
  change _ ≤ (univ.filter _).card at bound
  rw [far_pair_quota h p ne] at bound
  omega

end ConwayPrism.BCover.Fixed44
