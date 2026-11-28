import PrismBModel

/-! Link the entries of the finite tables to their B-colored prism orbits. -/
namespace ConwayPrism.BCover

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem base_tables_checked : targetPairs = pairs 2 ∧ capTable = demands := by decide +kernel

/-- The listed representatives partition all 60 allowable pairs of color 0. -/
theorem source_partition : (pairs 0).length = 60 ∧ (pairs 2).length = 60 ∧
    sources.Nodup ∧ (∀ p ∈ sources, p ∈ pairs 0) ∧
    (∀ p ∈ pairs 0, (sources.countP fun s => (pairOrbit s).contains p) = 1) := by decide +kernel

/-- Among distinct points of a single color only the matched (adjacent) pairs
have quota zero. Every other pair labels exactly one far vertex. -/
theorem same_color_quota : ∀ i j : Fin 36, i.val < j.val → color i.val = color j.val →
    quota i.val j.val = (if edge i.val j.val then 0 else 1) := by native_decide

/-- Each labeled base pair has one representative, with the same demand. -/
theorem coordinate_orbits : coordinates.length = 52 ∧ coordinates.Nodup ∧
    ∀ i j : Fin 36, i.val < j.val → color i.val ≠ 1 → color j.val ≠ 1 →
      (coordinates.countP (fun p => (pairOrbit p).contains (i.val,j.val))) = 1 ∧
      ∀ p ∈ coordinates, (i.val,j.val) ∈ pairOrbit p → quota p.1 p.2 = quota i.val j.val :=
  by native_decide

theorem quota_formulas : firstQuota = pack demands ∧
    thirdQuota = pack ((List.range 36).map targetAt) := by decide +kernel

theorem groups_checked : realGroups = orbitTable := by native_decide

theorem masks_checked : orbitTable.flatten.all (fun o => o.cost.two &&& o.cost.one == o.cost.two) = true :=
  by decide +kernel

theorem first_valid : firstQuota.Valid := valid_of_mask (by decide +kernel)
theorem third_valid : thirdQuota.Valid := valid_of_mask (by decide +kernel)

theorem rows_checked : ∀ j : Fin 12,
    ((layout (patterns[j.val]!)).mergeSort (· ≤ ·)) =
    ((thirdTables[j.val]!).mergeSort (· ≤ ·)) := by native_decide

theorem pattern_mem : ∀ p ∈ patterns, ∃ j : Fin 12, p = patterns[j.val]! := by decide +kernel

theorem all_twelve_feasible : patterns.length = 12 ∧ patterns.Nodup ∧
    thirdTables.Nodup ∧ ∀ j : Fin 12, checkProjection (thirdTables[j.val]!) = true :=
  by native_decide

end ConwayPrism.BCover
