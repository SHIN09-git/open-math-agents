import SepticTaylor

/-! Archimedean bounds for the two integer expressions forced by the gap. -/
namespace A113609.OrderSeven

private theorem coefficient_bounds {a k : ℤ} (ha : 3≤a) (hk : 1≤k) :
    0≤secondNum a k ∧ secondNum a k≤2*k*a^2 ∧
    0≤thirdNum a k ∧ thirdNum a k≤6*k^2*a^3 ∧
    (k-1)+(a-3)≤fourthNum a k ∧ fourthNum a k≤26*k^3*a^4 := by
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le ha
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hk
  simp only [secondNum,thirdNum,fourthNum]
  repeat' apply And.intro
  all_goals rw [←sub_nonneg]; ring_nf; positivity

/-- Under the contrary height assumption the multiple of m^4 has absolute value below m^4. -/
theorem cubic_small {a k b g t m x : ℤ} (ha : 3≤a) (hk : 1≤k) (ab : a≤b)
    (bk : b=7*k) (gg : 1≤g) (tt : 1≤t) (split : m=g*t) (cover : g≤b*t)
    (xp : 0≤x) (xu : x≤(2*g)^7) (large : 128*b^6<t) :
    |36*k^3*x-6*cubicPart a k m|<m^4 := by
  have ap : 0≤a := by omega
  have kp : 0≤k := by omega
  have b1 : 1≤b := by omega
  have gp : 0<g := by omega
  have m1 : 1≤m := split ▸ one_le_mul_of_one_le_of_one_le gg tt
  have mp : 0<m := by omega
  have kb : k≤b := by omega
  obtain ⟨s₀,s₁,q₀,q₁,_,_⟩ := coefficient_bounds ha hk
  have first : 36*k^3*x≤14*b^6*g*m^3 := calc
    36*k^3*x ≤ 36*k^3*(2*g)^7 := by gcongr
    _ ≤ 14*b^3*g^7 := by rw [bk]; nlinarith only [show 0≤k^3*g^7 by positivity]
    _ = (14*b^3*g^4)*g^3 := by ring
    _ ≤ (14*b^3*g^4)*(b*t)^3 := by gcongr
    _ = 14*b^6*g*m^3 := by rw [split]; ring
  have m13 : m≤m^3 := by simpa only [pow_one] using pow_le_pow_right₀ m1 (show 1≤3 by decide)
  have m23 : m^2≤m^3 := pow_le_pow_right₀ m1 (by decide)
  have linear : 36*k^2*a*m≤36*b^5*m^3 := calc
    _ ≤ 36*b^2*b*m^3 := by gcongr
    _ = 36*b^3*m^3 := by ring
    _ ≤ 36*b^5*m^3 := by gcongr; norm_num
  have quadratic : 18*k*secondNum a k*m^2≤36*b^5*m^3 := calc
    _ ≤ 18*k*(2*k*a^2)*m^2 := by gcongr
    _ ≤ 18*b*(2*b*b^2)*m^3 := by gcongr
    _ = 36*b^4*m^3 := by ring
    _ ≤ 36*b^5*m^3 := by gcongr; norm_num
  have cubic : 6*thirdNum a k*m^3≤36*b^5*m^3 := calc
    _ ≤ 6*(6*k^2*a^3)*m^3 := by gcongr
    _ ≤ 6*(6*b^2*b^3)*m^3 := by gcongr
    _ = 36*b^5*m^3 := by ring
  have enlarge : 36*b^5*m^3≤36*b^6*g*m^3 := calc
    _ ≤ 36*b^6*m^3 := by gcongr; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) gg) (by positivity)
  have cap : 128*b^6*g*m^3<m^4 := calc
    _ < t*g*m^3 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right large gp) (pow_pos mp _)
    _ = m^4 := by rw [split]; ring
  have pn₁ : 0≤36*k^3*x := by positivity
  have pn₂ : 0≤36*k^2*a*m := by positivity
  have pn₃ : 0≤18*k*secondNum a k*m^2 := by positivity
  have pn₄ : 0≤6*thirdNum a k*m^3 := by positivity
  unfold cubicPart
  apply abs_lt.mpr
  constructor <;> linarith only [first,linear,quadratic,cubic,enlarge,cap,pn₁,pn₂,pn₃,pn₄,
    show 0≤b^6*g*m^3 by positivity]

/-- The next numerator is nonzero and smaller than m once the cubic equality is forced. -/
theorem fourth_small {a k b g t m x : ℤ} (ha : 3≤a) (hk : 1≤k) (ab : a≤b)
    (bk : b=7*k) (exc : a≠3 ∨ k≠1) (gg : 1≤g) (split : m=g*t)
    (lower : m≤x) (xu : x≤(2*g)^7) (large : 128*b^6<t) :
    0<24*fourthNum a k ∧ 24*fourthNum a k<m := by
  obtain ⟨_,_,_,_,pos,bound⟩ := coefficient_bounds ha hk
  have bp : 0<b := by omega
  have gp : 0<g := by omega
  have kp : 0≤k := by omega
  have ap : 0≤a := by omega
  have bg : b<g := by
    by_contra! small
    have absurd : (2*g)^7<m := calc
      _ = g*(128*g^6) := by ring
      _ ≤ g*(128*b^6) := by gcongr
      _ < g*t := mul_lt_mul_of_pos_left large gp
      _ = m := split.symm
    omega
  constructor
  · omega
  · calc
      24*fourthNum a k ≤ 24*(26*k^3*a^4) := by gcongr
      _ ≤ 24*(26*k^3*b^4) := by gcongr
      _ ≤ 128*b^6*b := by rw [bk]; nlinarith only [show 0≤k^7 by positivity]
      _ ≤ 128*b^6*g := by gcongr
      _ < t*g := mul_lt_mul_of_pos_right large gp
      _ = m := by rw [split,mul_comm]

end A113609.OrderSeven
