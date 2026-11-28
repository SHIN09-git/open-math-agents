import PrismBSelection

/-! An explicit two-color projection where points 2 and 23 are forced to share four far vertices. -/
namespace ConwayPrism.BCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def forcedRows : List Nat := [8589935113,33562633,1073745937,268468241,263233,2147484801,17196646913,2151710721,167837697,1092616193,65674,33558546,17179934738,2147484226,1075839490,41986,9663677442,285245442,38273026,2298478594,17179870280,268959816,18253611144,134254600,268701704,8606720008,2283798536,10737418320,8848,4195472,151003152,8858632208,17314611216,2130496,16846912,598080,1077968960,1208221760,561280,134512768,2424960,9664200832,2449473664,4264448,17213428224,4465152,8724677120,2626560,268510208,17198744576,8627684352,8606978048,35921920,19327885312,8625618944,2418081792,1212219392,19331809280,289931264,18555600896]
theorem forced_projection_ok : checkProjection forcedRows = true := by decide +kernel
def order2 : List Nat := [561280,598080,2130496,2424960,2626560,35921920,38273026,268959816,289931264,1075839490,1092616193,2283798536,2418081792,8625618944,8724677120,9664200832,17198744576,17314611216,19327885312,8848,41986,65674,263233,4195472,4264448,4465152,16846912,33558546,33562633,134254600,134512768,151003152,167837697,268468241,268510208,268701704,285245442,1073745937,1077968960,1208221760,1212219392,2147484226,2147484801,2151710721,2298478594,2449473664,8589935113,8606720008,8606978048,8627684352,8858632208,9663677442,10737418320,17179870280,17179934738,17196646913,17213428224,18253611144,18555600896,19331809280]
def unique2 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16846912,0,0,0,134512768,151003152,0,0,268510208,0,0,0,1077968960,0,0,0,0,0,0,2449473664,8589935113,0,0,0,0,9663677442,0,0,0,0,17213428224,0,0,19331809280]
def q2 : Digits := ⟨29448582875,29448582848⟩
theorem q2_formula : q2 = pack ((List.range 36).map fun i => if color i != 1 then quota i 2 else 0) := by decide +kernel
private theorem same2 : (forcedRows.mergeSort (· ≤ ·)) = (order2.mergeSort (· ≤ ·)) := by native_decide
private theorem only2 : solutions (prepare (binaryChoices order2)) q2 = [unique2] := by native_decide
private theorem ids2 (use : Nat → Bool)
    (h : ∀ i, observe use forcedRows i = q2.atBit i) :
    (order2.map (pick use)).map Item.id = unique2 := by
  have perm : forcedRows.Perm order2 := by
    apply (List.mergeSort_perm _ (· ≤ ·)).symm.trans
    rw [same2]
    exact List.mergeSort_perm _ _
  have result := picked_solution order2 use (valid_of_mask (by decide +kernel) : q2.Valid)
    (fun i => by
      have he := (perm.filter use).countP_eq (fun m => m.testBit i)
      exact he.symm.trans (h i))
  rw [only2] at result
  exact List.mem_singleton.mp result
def order23 : List Nat := [8848,263233,598080,2130496,4195472,16846912,33558546,151003152,268468241,268959816,1073745937,1077968960,1208221760,2147484226,8858632208,10737418320,17179870280,17179934738,17314611216,41986,65674,561280,2424960,2626560,4264448,4465152,33562633,35921920,38273026,134254600,134512768,167837697,268510208,268701704,285245442,289931264,1075839490,1092616193,1212219392,2147484801,2151710721,2283798536,2298478594,2418081792,2449473664,8589935113,8606720008,8606978048,8625618944,8627684352,8724677120,9663677442,9664200832,17196646913,17198744576,17213428224,18253611144,18555600896,19327885312,19331809280]
def unique23 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65674,0,0,0,0,0,0,0,0,0,134512768,0,268510208,268701704,0,0,0,1092616193,0,0,2151710721,0,0,0,0,0,0,0,0,0,8724677120,9663677442,0,0,0,17213428224,0,0,19327885312,0]
def q23 : Digits := ⟨29451204235,29394581131⟩
theorem q23_formula : q23 = pack ((List.range 36).map fun i => if color i != 1 then quota i 23 else 0) := by decide +kernel
private theorem same23 : (forcedRows.mergeSort (· ≤ ·)) = (order23.mergeSort (· ≤ ·)) := by native_decide
private theorem only23 : solutions (prepare (binaryChoices order23)) q23 = [unique23] := by native_decide
private theorem ids23 (use : Nat → Bool)
    (h : ∀ i, observe use forcedRows i = q23.atBit i) :
    (order23.map (pick use)).map Item.id = unique23 := by
  have perm : forcedRows.Perm order23 := by
    apply (List.mergeSort_perm _ (· ≤ ·)).symm.trans
    rw [same23]
    exact List.mergeSort_perm _ _
  have result := picked_solution order23 use (valid_of_mask (by decide +kernel) : q23.Valid)
    (fun i => by
      have he := (perm.filter use).countP_eq (fun m => m.testBit i)
      exact he.symm.trans (h i))
  rw [only23] at result
  exact List.mem_singleton.mp result
def shared : List Nat := [134512768,268510208,9663677442,17213428224]
theorem four_forced (u v : Nat → Bool)
    (hu : ∀ i, observe u forcedRows i = q2.atBit i)
    (hv : ∀ i, observe v forcedRows i = q23.atBit i) :
    4 ≤ forcedRows.countP (fun m => u m && v m) := by
  have facts : ∀ m ∈ shared, m ≠ 0 ∧ m ∈ unique2 ∧ m ∈ unique23 ∧ m ∈ forcedRows :=
    by decide +kernel
  have sub : shared.toFinset ⊆ (forcedRows.filter (fun m => u m && v m)).toFinset := by
    intro m hm
    obtain ⟨nz,ha,hb,hf⟩ := facts m (List.mem_toFinset.mp hm)
    rw [←ids2 u hu] at ha
    rw [←ids23 v hv] at hb
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf, by simp [used_of_id nz ha,used_of_id nz hb]⟩)
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [show shared.toFinset.card = 4 by decide +kernel, ← List.countP_eq_length_filter] at bound
  exact bound

theorem forced_projection_contradiction (u v : Nat → Bool)
    (hu : ∀ i, observe u forcedRows i = q2.atBit i)
    (hv : ∀ i, observe v forcedRows i = q23.atBit i) :
    ¬ forcedRows.countP (fun m => u m && v m) ≤ quota 2 23 := by
  have h := four_forced u v hu hv
  rw [show quota 2 23 = 1 by decide +kernel]
  omega

end ConwayPrism.BCover
