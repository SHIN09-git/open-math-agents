import DecimalLift

/-! An integer gap after taking a common root of the power and its decimal cut-off. -/
namespace A113010Gap

private theorem integer_bernoulli (x r m : ℕ) :
    (x+m*r)*x^m ≤ x*(x+r)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (x+(m+1)*r)*x ≤ (x+m*r)*(x+r) := by
      nlinarith only [Nat.zero_le (m*r*r)]
    calc
      _ = ((x+(m+1)*r)*x)*x^m := by rw [pow_succ x]; ring
      _ ≤ ((x+m*r)*(x+r))*x^m := Nat.mul_le_mul_right _ hstep
      _ = ((x+m*r)*x^m)*(x+r) := by ring
      _ ≤ (x*(x+r)^m)*(x+r) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

private theorem root_gap {x y m : ℕ} (hx : 0<x)
    (hlo : x^m < y^m) (hhi : y^m ≤ 10*x^m) :
    x<y ∧ m*(y-x) ≤ 9*x := by
  have hxy : x<y := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h _)) hlo
  have h := integer_bernoulli x (y-x) m
  rw [show x+(y-x)=y by omega] at h
  have h' : (x+m*(y-x))*x^m ≤ (10*x)*x^m := calc
    _ ≤ x*y^m := h
    _ ≤ x*(10*x^m) := Nat.mul_le_mul_left _ hhi
    _ = _ := by ring
  have hb := Nat.le_of_mul_le_mul_right h' (Nat.pow_pos hx)
  exact ⟨hxy,by omega⟩

/-- If m divides the digit length and s=m*h, then u^h lies strictly below
a power of ten, within 9*u^h/m of it. Valid for arbitrary primitive cores and shifts. -/
theorem lift_root_gap {u s k m h : ℕ} (hu : 0<u) (hlift : DecimalLift u s k)
    (hs : s=m*h) (hd : m ∣ 10^k*u) :
    ∃ b : ℕ, (Nat.digits 10 (u^s)).length=m*b ∧
      u^h < 10^b ∧ m*(10^b-u^h) ≤ 9*u^h := by
  have hks : m ∣ k*s := ⟨k*h,by rw [hs]; ring⟩
  have hadd : m ∣ k*s+(Nat.digits 10 (u^s)).length := hlift.2.symm ▸ hd
  have hlen := (Nat.dvd_add_iff_left hks).mpr (show m ∣ (Nat.digits 10 (u^s)).length+k*s by rwa [Nat.add_comm])
  obtain ⟨b,hb⟩ := hlen
  have hv := Nat.lt_base_pow_length_digits (m:=u^s) (by decide : 1 < 10)
  have hw := Nat.base_pow_length_digits_le 10 (u^s) (by decide) (Nat.pow_pos hu).ne'
  have hpow : u^s=(u^h)^m := by rw [← pow_mul,hs,mul_comm m h]
  have hp : (10:ℕ)^(m*b)=(10^b)^m := by rw [← pow_mul,mul_comm m b]
  rw [hb,hp,hpow] at hv hw
  exact ⟨b,hb,root_gap (Nat.pow_pos hu) hv hw⟩

/-- Bounded primitive core and bounded denominator of d/s force a bounded exponent. -/
theorem lift_exponent_bound {u s k m h U H : ℕ} (hu : 0<u) (hlift : DecimalLift u s k)
    (hs : s=m*h) (hd : m ∣ 10^k*u) (hu' : u≤U) (hh : h≤H) :
    s ≤ 9*H*U^H := by
  obtain ⟨b,_,hpos,hgap⟩ := lift_root_gap hu hlift hs hd
  have hm : m ≤ 9*u^h := (show m ≤ m*(10^b-u^h) by
    simpa using (Nat.mul_le_mul_left m (show 1 ≤ 10^b-u^h by omega))).trans hgap
  have huH : u^h ≤ U^H := (Nat.pow_le_pow_left hu' h).trans (Nat.pow_le_pow_right (by omega) hh)
  calc
    s = m*h := hs
    _ ≤ (9*U^H)*H := Nat.mul_le_mul (hm.trans (Nat.mul_le_mul_left 9 huH)) hh
    _ = _ := by ring

/-- The two explicit finite search bounds applied to any upstream fixed point,
with no upper bound assumed on the number of decimal zeros. -/
theorem fixed_core_bounds {n u k U H : ℕ} (hu : 0<u) (hu' : u≤U)
    (hf : OeisA113010.a n=n) (hd : (Nat.digits 10 n).length=10^k*u)
    (hh : digitSum n/(digitSum n).gcd (10^k*u) ≤ H) :
    digitSum n ≤ 9*H*U^H ∧ 5^k ≤ digitSum n := by
  let s := digitSum n
  let d := 10^k*u
  have hl := (fixed_iff_lift u s k hu).mp ⟨n,hf,hd,rfl⟩
  have hmul : s=(s.gcd d)*(s/(s.gcd d)) := by
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left s d)).symm
  exact ⟨lift_exponent_bound hu hl hmul (Nat.gcd_dvd_right s d) hu' hh,lift_shift_bound hu hl⟩

end A113010Gap

