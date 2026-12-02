import SepticTaylor
import Mathlib.Data.ZMod.Basic

/-! Integer consequences of the modular Taylor identities. -/
namespace A113609.OrderSeven

private theorem nilpotent (m d : ℕ) : (m:ZMod (m^d))^d=0 := by
  rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem reduce_gap {m C a k : ℕ} (N : ℕ)
    (gap : (1+(m:ℤ)*C)^k=2-(1-(m:ℤ))^a) :
    (1+(m:ZMod N)*C)^k=2-(1-(m:ZMod N))^a := by
  have z := congrArg (fun u : ℤ => (u:ZMod N)) gap
  push_cast at z
  exact z

theorem cubic_divides {m C a k : ℕ} (gap : (1+(m:ℤ)*C)^k=2-(1-(m:ℤ))^a) :
    (m:ℤ)^4 ∣ 36*(k:ℤ)^3*((m:ℤ)*C)-6*cubicPart (a:ℤ) (k:ℤ) (m:ℤ) := by
  have z := cubic_congruence (m:ZMod (m^4)) (C:ZMod (m^4)) a k (nilpotent m 4)
    (reduce_gap _ gap)
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [cubicPart,secondNum,thirdNum] using sub_eq_zero.mpr z

/-- If the cubic approximation is exact over the integers, the next coefficient
must be a multiple of the original modulus, apart from the explicit factor 24. -/
theorem coefficient_divides {m C a k : ℕ} (hm : 0<m)
    (gap : (1+(m:ℤ)*C)^k=2-(1-(m:ℤ))^a)
    (eq : 36*(k:ℤ)^3*((m:ℤ)*C)=6*cubicPart (a:ℤ) (k:ℤ) (m:ℤ)) :
    (m:ℤ) ∣ 24*fourthNum (a:ℤ) (k:ℤ) := by
  let R := ZMod (m^5)
  have z := quartic_congruence (m:R) (C:R) a k (nilpotent m 5) (reduce_gap _ gap)
  have co : 36*(k:R)^3*((m:R)*C)=6*cubicPart (a:R) (k:R) (m:R) := by
    have h := congrArg (fun u : ℤ => (u:R)) eq
    simpa [R,cubicPart,secondNum,thirdNum] using h
  have vanish : (m:R)^4*(24*fourthNum (a:R) (k:R))=0 := by
    linear_combination z-16*(k:R)*co
  have d : (m:ℤ)^5∣(m:ℤ)^4*(24*fourthNum (a:ℤ) (k:ℤ)) := by
    rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [fourthNum,R] using vanish
  rw [show (m:ℤ)^5=(m:ℤ)^4*m by ring] at d
  exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 4 (by exact_mod_cast hm.ne')) d

end A113609.OrderSeven
