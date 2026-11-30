import EndpointDigits

/-! Searching for fixed points by the digit sum of a power before restoring decimal zeros. -/
namespace A113010Gap

/-- Appending k zeros to a possible base u gives two exact equations on its power. -/
def DecimalLift (u s k : ℕ) : Prop :=
  digitSum (u^s) = s ∧ k*s + (Nat.digits 10 (u^s)).length = 10^k*u

private theorem lift_power (u s k : ℕ) : (10^k*u)^s = 10^(k*s)*u^s := by
  rw [mul_pow, pow_mul]

theorem lift_digit_data (u s k : ℕ) (hu : 0 < u) :
    digitSum ((10^k*u)^s) = digitSum (u^s) ∧
    (Nat.digits 10 ((10^k*u)^s)).length = k*s + (Nat.digits 10 (u^s)).length := by
  rw [lift_power, digitSum_shift, Nat.digits_base_pow_mul (by decide) (Nat.pow_pos hu)]
  simp

/-- Exact equivalence, with both directions tied to the upstream fixed-point equation. -/
theorem fixed_iff_lift (u s k : ℕ) (hu : 0 < u) :
    (∃ n : ℕ, OeisA113010.a n = n ∧
      (Nat.digits 10 n).length = 10^k*u ∧ digitSum n = s) ↔ DecimalLift u s k := by
  obtain ⟨hS,hD⟩ := lift_digit_data u s k hu
  constructor
  · rintro ⟨n,hf,hlen,hsum⟩
    change (Nat.digits 10 n).length ^ digitSum n = n at hf
    rw [hlen, hsum] at hf
    rw [← hf] at hlen hsum
    exact ⟨hS.symm.trans hsum,hD.symm.trans hlen⟩
  · rintro ⟨hsum,hlen⟩
    have h1 := hS.trans hsum
    have h2 := hD.trans hlen
    refine ⟨(10^k*u)^s,?_,h2,h1⟩
    change (Nat.digits 10 ((10^k*u)^s)).length ^ digitSum ((10^k*u)^s) = _
    rw [h1,h2]

/-- After the width test has isolated the exponent, the primitive power's
digit sum is the only outstanding condition. -/
theorem fixed_length_iff_core_sum {u k s : ℕ} (hu : 0 < u) (hd : 10 ≤ 10^k*u)
    (hw : Width ((10^k*u)^s) (10^k*u)) :
    (∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^k*u) ↔
      digitSum (u^s)=s := by
  let d := 10^k*u
  have actual : ∀ x : ℕ, 0 < x → Width x (Nat.digits 10 x).length := fun x hx =>
    ⟨Nat.base_pow_length_digits_le 10 x (by decide) hx.ne',Nat.lt_base_pow_length_digits (by decide)⟩
  constructor
  · rintro ⟨n,hf,hlen⟩
    let e := digitSum n
    have h := (fixed_iff_lift u e k hu).mp ⟨n,hf,hlen,rfl⟩
    have hnum : d^e=n := by
      change (Nat.digits 10 n).length ^ digitSum n = n at hf
      simpa only [hlen,d,e] using hf
    have hpos : 0<n := hnum ▸ Nat.pow_pos (by dsimp [d]; positivity)
    have hw' : Width (d^e) d := by rw [hnum]; simpa only [hlen] using actual n hpos
    have he := width_exp_unique hd hw' hw
    exact he ▸ h.1
  · intro he
    have hp : 0 < d^s := Nat.pow_pos (by dsimp [d]; positivity)
    have ha := actual (d^s) hp
    have hl : (Nat.digits 10 (d^s)).length=d :=
      le_antisymm (width_mono ha hw le_rfl) (width_mono hw ha le_rfl)
    have hdata := lift_digit_data u s k hu
    obtain ⟨n,h1,h2,_⟩ := (fixed_iff_lift u s k hu).mpr ⟨he,hdata.2.symm.trans hl⟩
    exact ⟨n,h1,h2⟩

/-- For each digit-sum pair the search over decimal shifts is finite,
with a bound that does not depend on the primitive base. -/
theorem lift_shift_bound {u s k : ℕ} (hu : 0 < u) (h : DecimalLift u s k) : 5^k ≤ s := by
  have hs : 0 < s := by
    by_contra! hh
    have hz : s=0 := by omega
    have he := h.1
    rw [hz,pow_zero] at he
    exact (by decide : digitSum 1 ≠ 0) he
  have hsmall : u < 10^u := (Nat.lt_two_pow_self (n:=u)).trans_le (Nat.pow_le_pow_left (by decide) u)
  have hlen : (Nat.digits 10 (u^s)).length ≤ u*s :=
    (Nat.digits_length_le_iff (by decide) _).mpr (by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hsmall hs.ne')
  have hku : k ≤ k*u := by simpa using (Nat.mul_le_mul_left k hu)
  have h10 : 10^k ≤ (k+1)*s := by
    apply Nat.le_of_mul_le_mul_right (c:=u) _ hu
    calc
      _ = k*s+(Nat.digits 10 (u^s)).length := h.2.symm
      _ ≤ (k+u)*s := by rw [Nat.add_mul]; omega
      _ ≤ (k*u+u)*s := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c:=2^k) _ (by positivity)
  calc
    5^k*2^k = 10^k := (mul_pow 5 2 k).symm
    _ ≤ (k+1)*s := h10
    _ ≤ 2^k*s := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=k))
    _ = s*2^k := mul_comm _ _

private theorem pow_ten_slope (j : ℕ) : 1+9*j ≤ 10^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

private theorem length_exp_lt {d s : ℕ} (hd : 2 ≤ d)
    (hlen : (Nat.digits 10 (d^s)).length = d) : s < 4*d := by
  have h := Nat.lt_base_pow_length_digits (m:=d^s) (by decide : 1 < 10)
  rw [hlen] at h
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^s ≤ d^s := Nat.pow_le_pow_left hd _
    _ < 10^d := h
    _ ≤ (2^4)^d := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*d) := (pow_mul _ _ _).symm

private theorem no_later_lift {u s k l : ℕ} (hu : 2 ≤ u)
    (hk : DecimalLift u s k) (hl : DecimalLift u s l) (hkl : k < l) : False := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  have hj : 0 < j := by omega
  let d := 10^k*u
  have hd : 2 ≤ d := by
    apply hu.trans
    dsimp [d]
    simpa using (Nat.mul_le_mul_right u (Nat.pow_pos (n:=k) (by decide : 0 < 10)))
  have hlen := (lift_digit_data u s k (by omega)).2.trans hk.2
  have hs : s < 4*d := length_exp_lt hd hlen
  have hdj : d+j*s=d*10^j := calc
    d+j*s = (k*s+(Nat.digits 10 (u^s)).length)+j*s := by rw [hk.2]
    _ = (k+j)*s+(Nat.digits 10 (u^s)).length := by ring
    _ = 10^(k+j)*u := hl.2
    _ = d*10^j := by dsimp [d]; rw [pow_add]; ring
  have hmul := Nat.mul_le_mul_left d (pow_ten_slope j)
  have hcancel : (9*d)*j ≤ s*j := by
    rw [← hdj] at hmul
    nlinarith only [hmul]
  have hfinal := Nat.le_of_mul_le_mul_right hcancel hj
  omega

/-- At most one decimal shift can turn an exact digit-sum pair into a fixed point. -/
theorem lift_unique {u s k l : ℕ} (hu : 2 ≤ u) (hk : DecimalLift u s k)
    (hl : DecimalLift u s l) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact (no_later_lift hu hk hl h).elim
  · exact h
  · exact (no_later_lift hu hl hk h).elim

theorem two_digit_sum_examples : digitSum (2^5)=5 ∧ digitSum (2^70)=70 ∧
    (Nat.digits 10 (2^70)).length=22 := by decide +kernel

theorem five_lifts_iff (k : ℕ) : DecimalLift 2 5 k ↔ k=0 := by
  have h0 : DecimalLift 2 5 0 := by unfold DecimalLift; decide +kernel
  exact ⟨fun h => lift_unique (by decide) h h0,fun h => h ▸ h0⟩

theorem seventy_never_lifts (k : ℕ) : ¬ DecimalLift 2 70 k := by
  intro h
  have hd := h.2
  rw [two_digit_sum_examples.2.2] at hd
  cases k with
  | zero => simp at hd
  | succ k => rw [pow_succ] at hd; omega

/-- A third fixed point in the entire family would supply a new exponent with S(2^s)=s. -/
theorem new_two_exponent {n k : ℕ} (hf : OeisA113010.a n=n)
    (hd : (Nat.digits 10 n).length=10^k*2) (hn : n≠32) :
    ∃ s : ℕ, digitSum (2^s)=s ∧ s≠5 ∧ s≠70 ∧ n=(10^k*2)^s := by
  let s := digitSum n
  have h := (fixed_iff_lift 2 s k (by decide)).mp ⟨n,hf,hd,rfl⟩
  change (Nat.digits 10 n).length ^ s = n at hf
  rw [hd] at hf
  refine ⟨s,h.1,?_,?_,hf.symm⟩
  · intro he
    rw [he] at h hf
    rw [(five_lifts_iff _).mp h] at hf
    exact hn hf.symm
  · intro he
    rw [he] at h
    exact seventy_never_lifts k h

end A113010Gap

