import OrderLift

/-! The second binomial coefficient in the gap equation, modulo (p+1)^3. -/
namespace A113609.OrderFive

private theorem double_binomial (x : ℤ) (s : ℕ) :
    ∃ z : ℤ, 2*(1+x)^s=2+2*(s:ℤ)*x+(s:ℤ)*((s:ℤ)-1)*x^2+x^3*z := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(s:ℤ)*((s:ℤ)-1)+(1+x)*z,?_⟩
    rw [pow_succ,←mul_assoc,hz]
    push_cast
    ring

/-- If kC=a+mn with m=p+1, the next lift forces the displayed integer
to be a multiple of m. The proof clears 2 and k without modular division. -/
theorem second_lift {p a k C n : ℕ} (oa : Odd a) (hk : 0<k)
    (first : k*C=a+(p+1)*n) (gap : p^a+2 ≡ (1+(p+1)*C)^k [MOD (p+1)^3]) :
    p+1 ∣ 2*k*n+(k-1)*a^2+k*a*(a-1) := by
  let m : ℤ := (p:ℤ)+1
  have mp : 0 < m := by dsimp [m]; omega
  have e : (k:ℤ)*C=a+m*n := by dsimp [m]; exact_mod_cast first
  obtain ⟨w,hw⟩ := gap.dvd
  push_cast at hw
  have g : (p:ℤ)^a+2=(1+m*C)^k-m^3*w := by dsimp [m]; linarith only [hw]
  obtain ⟨u,hu⟩ := double_binomial (-m) a
  obtain ⟨v,hv⟩ := double_binomial (m*C) k
  rw [show 1+(-m)=-(p:ℤ) by dsimp [m]; ring,oa.neg_pow] at hu
  have coeff : 2*(n:ℤ)+(a:ℤ)*((a:ℤ)-1)+(k:ℤ)*((k:ℤ)-1)*C^2=m*(u-(C:ℤ)^3*v+2*w) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 mp.ne')
    linear_combination -hu - hv - 2*g - 2*m*e
  have squares : ((k:ℤ)*C)^2-(a:ℤ)^2=m*n*((k:ℤ)*C+a) := by
    calc ((k:ℤ)*C)^2-(a:ℤ)^2 = ((k:ℤ)*C-a)*((k:ℤ)*C+a) := by ring
         _ = _ := by rw [show (k:ℤ)*C-a=m*n by linarith only [e]]
  have dz : m ∣ 2*(k:ℤ)*n+((k:ℤ)-1)*(a:ℤ)^2+(k:ℤ)*a*((a:ℤ)-1) := by
    refine ⟨(k:ℤ)*(u-(C:ℤ)^3*v+2*w)-((k:ℤ)-1)*n*((k:ℤ)*C+a),?_⟩
    linear_combination (k:ℤ)*coeff - ((k:ℤ)-1)*squares
  have ap := oa.pos
  dsimp [m] at dz
  exact_mod_cast (show ((p+1:ℕ):ℤ) ∣ ((2*k*n+(k-1)*a^2+k*a*(a-1):ℕ):ℤ) by
    push_cast [Nat.cast_sub (by omega : 1≤k),Nat.cast_sub (by omega : 1≤a)]
    exact dz)

end A113609.OrderFive
