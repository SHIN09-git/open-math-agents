import EndpointVerification

/-! Independent compiled Lean computation of the 140-million-digit suffix of 6^613612926. -/
namespace A113010Gap.Certificate

set_option maxHeartbeats 0 in
theorem six_core_numeric : suffixValue 6 613612926 140000000 26 = 630014399 := by
  native_decide

private theorem exceeds_of_suffix {a s k h v : ℕ} (hs : s < 2^32) (hk : k ≤ 4*2^h)
    (hc : suffixValue a s k h = v) (hv : s < v) : s < digitSum (a^s) :=
  ((hv.trans_eq hc.symm).trans_eq (suffixValue_eq hs hk)).trans_le (suffix_le _ _)

theorem six_core_exceeds : 613612926 < digitSum (6^613612926) :=
  exceeds_of_suffix (by decide) (by decide) six_core_numeric (by decide)

end A113010Gap.Certificate

