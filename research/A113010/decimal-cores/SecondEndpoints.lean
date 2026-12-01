import EndpointFamily

/-! Small kernel-only evaluations of the exact tails at the second interval. -/
namespace A113010Gap

attribute [local irreducible] digitSum

private def secondRightRemainder : ℕ :=
  382834603485269423889814953361777400766711781585072138511837107068736572412142984284618332796092416

/-- Stripping decimal zeros on the left, the 196-digit and 99-digit suffixes in the
second interval have sums 1763 and 446, respectively. -/
theorem second_endpoint_sums :
    digitSum (((10^98-1)^(10^98-1)) % 10^196) = 1763 ∧
    digitSum (((10^100+1306)^(10^98+13)) % 10^99) = 446 := by
  constructor
  · have hl := (lower_suffix_formula 98 (by decide)).2
    try dsimp only at hl
    simp only [show (2:ℕ)*98 = 196 by decide, show (18:ℕ)*98-1 = 1763 by decide] at hl
    exact hl
  let a : ℕ := (10^100+1306)^(10^98+13)
  have hh₂ := upper_suffix_formula 2 (by decide)
  try dsimp only at hh₂
  simp only [show (10:ℕ)^2=100 by decide, show (100:ℕ)-2=98 by decide,
    show (13:ℕ)*100+6=1306 by decide, show (98:ℕ)+1=99 by decide] at hh₂
  obtain ⟨ha₂,ha₅⟩ := hh₂
  change a ≡ 0 [MOD 2^99] at ha₂
  change a ≡ 1306^13 [MOD 5^99] at ha₅
  have hr₂ : secondRightRemainder ≡ 0 [MOD 2^99] := by decide +kernel
  have hr₅ : secondRightRemainder ≡ 1306^13 [MOD 5^99] := by decide +kernel
  have hc : (2^99).Coprime (5^99) := by decide +kernel
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha₂.trans hr₂.symm, ha₅.trans hr₅.symm⟩
  rw [← mul_pow] at hh
  change a % 10^99 = secondRightRemainder % 10^99 at hh
  rw [Nat.mod_eq_of_lt (by decide +kernel : secondRightRemainder < 10^99)] at hh
  change digitSum (a % 10^99) = 446
  rw [hh]
  unfold digitSum
  decide +kernel

end A113010Gap
