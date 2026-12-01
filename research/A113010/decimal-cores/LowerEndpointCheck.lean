import DecimalCertificate

/-! Independent Lean computation of the 225,000,000-digit suffix for the lower endpoint. -/
namespace A113010Gap.Certificate

set_option maxHeartbeats 0 in
theorem lower_numeric : suffixValue 999999999 999999999 225000000 26 = 1012516709 := by
  native_decide

end A113010Gap.Certificate
