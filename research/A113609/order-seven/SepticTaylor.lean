import Mathlib.Tactic

/-! Integer Taylor coefficients for the inverse of (1+x)^k at 1. -/
namespace A113609.OrderSeven
variable {R : Type*} [CommRing R]

/-- Numerator of the quadratic coefficient, with its sign removed. -/
def secondNum (a k : R) : R := k*a*(a-1)+(k-1)*a^2

/-- Numerator of the cubic coefficient. -/
def thirdNum (a k : R) : R :=
  k^2*a*(a-1)*(a-2)+3*k*(k-1)*a^2*(a-1)+(k-1)*(2*k-1)*a^3

/-- Numerator of the fourth coefficient, with its sign removed. -/
def fourthNum (a k : R) : R :=
  k^3*a*(a-1)*(a-2)*(a-3) +
    k^2*(k-1)*(4*a^2*(a-1)*(a-2)+3*a^2*(a-1)^2) +
    6*k*(k-1)*(2*k-1)*a^3*(a-1)+(k-1)*(2*k-1)*(3*k-1)*a^4

def cubicPart (a k m : R) : R := 6*k^2*a*m-3*k*secondNum a k*m^2+thirdNum a k*m^3

private def jet3 (s x : R) : R :=
  6+6*s*x+3*s*(s-1)*x^2+s*(s-1)*(s-2)*x^3

private def jet4 (s x : R) : R :=
  4*jet3 s x+s*(s-1)*(s-2)*(s-3)*x^4

private theorem binomial3 (x : R) (h : x^4=0) (s : ℕ) :
    6*(1+x)^s=jet3 (s:R) x := by
  induction s with
  | zero => simp [jet3]
  | succ s ih =>
    rw [pow_succ,←mul_assoc,ih]
    simp only [Nat.cast_succ,jet3]
    linear_combination (s:R)*((s:R)-1)*((s:R)-2)*h

private theorem binomial4 (x : R) (h : x^5=0) (s : ℕ) :
    24*(1+x)^s=jet4 (s:R) x := by
  induction s with
  | zero => simp [jet4,jet3]; norm_num
  | succ s ih =>
    rw [pow_succ,←mul_assoc,ih]
    simp only [Nat.cast_succ,jet4,jet3]
    linear_combination (s:R)*((s:R)-1)*((s:R)-2)*((s:R)-3)*h

private theorem compose3 (x : R) (h : x^4=0) (s : ℕ) (c₁ c₂ c₃ : R) :
    let u := (1+x)^s-1
    let v : R := s
    6*(c₁*u+c₂*u^2+c₃*u^3) =
      6*v*c₁*x + (3*v*(v-1)*c₁+6*v^2*c₂)*x^2 +
      (v*(v-1)*(v-2)*c₁+6*v^2*(v-1)*c₂+6*v^3*c₃)*x^3 := by
  dsimp only
  have h₁ := binomial3 x h s
  have h₂ := binomial3 x h (s*2)
  have h₃ := binomial3 x h (s*3)
  simp only [pow_mul,Nat.cast_mul,Nat.cast_ofNat,jet3] at h₁ h₂ h₃
  linear_combination (c₁-2*c₂+3*c₃)*h₁+(c₂-3*c₃)*h₂+c₃*h₃

private theorem compose4 (x : R) (h : x^5=0) (s : ℕ) (c₁ c₂ c₃ c₄ : R) :
    let u := (1+x)^s-1
    let v : R := s
    24*(c₁*u+c₂*u^2+c₃*u^3+c₄*u^4) =
      24*v*c₁*x + (12*v*(v-1)*c₁+24*v^2*c₂)*x^2 +
      (4*v*(v-1)*(v-2)*c₁+24*v^2*(v-1)*c₂+24*v^3*c₃)*x^3 +
      (v*(v-1)*(v-2)*(v-3)*c₁ +
        (8*v^2*(v-1)*(v-2)+6*v^2*(v-1)^2)*c₂ +
        36*v^3*(v-1)*c₃+24*v^4*c₄)*x^4 := by
  dsimp only
  have h₁ := binomial4 x h s
  have h₂ := binomial4 x h (s*2)
  have h₃ := binomial4 x h (s*3)
  have h₄ := binomial4 x h (s*4)
  simp only [pow_mul,Nat.cast_mul,Nat.cast_ofNat,jet4,jet3] at h₁ h₂ h₃ h₄
  linear_combination (c₁-2*c₂+3*c₃-4*c₄)*h₁ + (c₂-3*c₃+6*c₄)*h₂ +
    (c₃-4*c₄)*h₃+c₄*h₄

/-- The gap modulo m^4 determines the cubic polynomial after clearing denominators. -/
theorem cubic_congruence (m C : R) (a k : ℕ) (nil : m^4=0)
    (gap : (1+m*C)^k=2-(1-m)^a) : 36*(k:R)^3*(m*C)=6*cubicPart (a:R) (k:R) m := by
  let c₁ : R := 6*(k:R)^2
  let c₂ : R := -3*(k:R)*((k:R)-1)
  let c₃ : R := ((k:R)-1)*(2*(k:R)-1)
  have l := compose3 (m*C) (by rw [mul_pow,nil,zero_mul]) k c₁ c₂ c₃
  have negnil : (-m)^4=0 := (show (-m)^4=m^4 by ring).trans nil
  have r := compose3 (-m) negnil a (-c₁) c₂ (-c₃)
  dsimp only at l r
  rw [gap] at l
  rw [←sub_eq_add_neg] at r
  dsimp only [c₁,c₂,c₃,cubicPart,secondNum,thirdNum] at *
  linear_combination r-l

/-- One more coefficient detects the case in which the cubic congruence is an exact equality. -/
theorem quartic_congruence (m C : R) (a k : ℕ) (nil : m^5=0)
    (gap : (1+m*C)^k=2-(1-m)^a) :
    576*(k:R)^4*(m*C)=24*(4*(k:R)*cubicPart (a:R) (k:R) m-fourthNum (a:R) (k:R)*m^4) := by
  let c₁ : R := 24*(k:R)^3
  let c₂ : R := -12*(k:R)^2*((k:R)-1)
  let c₃ : R := 4*(k:R)*((k:R)-1)*(2*(k:R)-1)
  let c₄ : R := -((k:R)-1)*(2*(k:R)-1)*(3*(k:R)-1)
  have l := compose4 (m*C) (by rw [mul_pow,nil,zero_mul]) k c₁ c₂ c₃ c₄
  have negnil : (-m)^5=0 := by rw [show (-m)^5= -(m^5) by ring,nil,neg_zero]
  have r := compose4 (-m) negnil a (-c₁) c₂ (-c₃) c₄
  dsimp only at l r
  rw [gap] at l
  rw [←sub_eq_add_neg] at r
  dsimp only [c₁,c₂,c₃,c₄,cubicPart,secondNum,thirdNum,fourthNum] at *
  linear_combination r-l

end A113609.OrderSeven
