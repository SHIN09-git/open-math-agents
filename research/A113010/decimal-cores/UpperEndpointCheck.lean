import DecimalCertificate

/-! Independent Lean computation of the 225,000,000-digit suffix for the upper endpoint. -/
namespace A113010Gap.Certificate

set_option maxHeartbeats 0 in
theorem upper_numeric : suffixValue 10000000136 1000000013 225000000 26 = 1012512019 := by
  native_decide

end A113010Gap.Certificate
