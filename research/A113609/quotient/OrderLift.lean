import MirrorOrders

/-! One lift of the order congruence leaves at most one small coprime exponent pair. -/
namespace A113609.Quotient
open Mirror

/-- Write r^D=1+(p+1)C and b=Dk. Expansion modulo (p+1)^2 forces a≡kC. -/
theorem square_lift {p r a D k C : ℕ} (hr : 0<r) (oa : Odd a)
    (lift : r^D=1+(p+1)*C) (gap : p^a+2=r^(D*k)) : a ≡ k*C [MOD p+1] := by
  have hpow : p^a+2=(r^D)^k := by rwa [←pow_mul]
  have dv : p+1∣r^D-1 := ⟨C,by omega⟩
  obtain ⟨z,hz⟩ := square_divides oa (Nat.one_le_pow _ _ hr) dvd_rfl dv hpow
  have rv : ((r^D:ℕ):ℤ)-1=((p:ℤ)+1)*C := by rw [lift]; push_cast; ring
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (show (p:ℤ)+1≠0 by omega)
  push_cast at hz
  push_cast at rv
  rw [rv] at hz
  linear_combination hz

/-- Small cross-products turn the modular equality of two reduced fractions
into equality of both numerators and both denominators. -/
theorem unique_small_pair {m C a k a' k' : ℕ} (kpos : 0<k)
    (cp : a.Coprime k) (cp' : a'.Coprime k') (h : a ≡ k*C [MOD m])
    (h' : a' ≡ k'*C [MOD m]) (small : a * k' < m) (small' : a' * k < m) :
    a=a' ∧ k=k' := by
  have eq : a*k' ≡ a'*k [MOD m] := calc
    a*k' ≡ k*C*k' [MOD m] := h.mul_right k'
    _ = k'*C*k := by ring
    _ ≡ a'*k [MOD m] := (h'.mul_right k).symm
  change (a*k')%m=(a'*k)%m at eq
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] at eq
  have d : k∣k' := cp.symm.dvd_of_dvd_mul_left (show k∣a*k' by rw [eq]; exact dvd_mul_left _ _)
  have d' : k'∣k := cp'.symm.dvd_of_dvd_mul_left (show k'∣a'*k by rw [←eq]; exact dvd_mul_left _ _)
  have keq := Nat.dvd_antisymm d d'
  subst k'
  exact ⟨Nat.eq_of_mul_eq_mul_right kpos eq,rfl⟩

end A113609.Quotient
