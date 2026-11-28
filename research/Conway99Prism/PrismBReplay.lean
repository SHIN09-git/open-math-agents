import PrismBData

/-! Closed finite checks of the exact projected layouts and all ways to place vertex 2. -/
namespace ConwayPrism.BCover
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem classified : solutions (prepare orbitTable) firstQuota = patterns := by native_decide

theorem all_blocked : ∀ j : Fin 12, solutions (prepare (binaryChoices thirdTables[j.val]!)) thirdQuota = [] :=
  by native_decide
end ConwayPrism.BCover
