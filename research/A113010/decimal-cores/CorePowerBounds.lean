import DecimalBounds

/-! Width certificates from integer mantissas. A large power is kept between
two small integers times the same power of ten. No decimal digits of that large power
are evaluated by the width lemmas. -/
namespace A113010Gap.CoreBounds

structure Frame where
  lo : ℕ
  hi : ℕ
  place : ℕ
  deriving DecidableEq

def encloses (u R T : ℕ) (v : Frame) : Prop :=
  v.lo*10^v.place ≤ T*u^R ∧ T*u^R ≤ v.hi*10^v.place

def advance (T : ℕ) (v : Frame) (z : ℕ) : Frame :=
  let den := T^9*10^z
  ⟨v.lo^10 / den, v.hi^10 / den + 1, v.place*10+z⟩

private theorem advance_encloses {u R T : ℕ} {v : Frame} (ht : 0 < T)
    (h : encloses u R T v) (z : ℕ) : encloses u (R*10) T (advance T v z) := by
  let den := T^9*10^z
  have hden : 0 < den := by dsimp [den]; positivity
  have hdivlo := Nat.div_mul_le_self (v.lo^10) den
  have hdivhi : v.hi^10 ≤ (v.hi^10/den+1)*den :=
    (Nat.lt_mul_div_succ (v.hi^10) hden).le.trans_eq (mul_comm _ _)
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=T^9) _ (by positivity)
    calc
      _ = (v.lo^10/den*den)*(10^v.place)^10 := by
        dsimp [advance,den]; rw [pow_add,pow_mul]; ring
      _ ≤ v.lo^10*(10^v.place)^10 := Nat.mul_le_mul_right _ hdivlo
      _ = (v.lo*10^v.place)^10 := (mul_pow _ _ _).symm
      _ ≤ (T*u^R)^10 := Nat.pow_le_pow_left h.1 _
      _ = _ := by rw [mul_pow,pow_mul]; ring
  · apply Nat.le_of_mul_le_mul_right (c:=T^9) _ (by positivity)
    calc
      _ = (T*u^R)^10 := by rw [mul_pow,pow_mul]; ring
      _ ≤ (v.hi*10^v.place)^10 := Nat.pow_le_pow_left h.2 _
      _ = v.hi^10*(10^v.place)^10 := mul_pow _ _ _
      _ ≤ (v.hi^10/den+1)*den*(10^v.place)^10 := Nat.mul_le_mul_right _ hdivhi
      _ = _ := by dsimp [advance,den]; rw [pow_add,pow_mul]; ring

def trace (T u : ℕ) (zs : List ℕ) : Frame :=
  zs.foldl (advance T) ⟨T*u,T*u,0⟩

private theorem fold_encloses {T u : ℕ} (ht : 0 < T) (zs : List ℕ) (v : Frame) (R : ℕ)
    (h : encloses u R T v) : encloses u (R*10^zs.length) T (zs.foldl (advance T) v) := by
  induction zs generalizing v R with
  | nil => simpa using h
  | cons z zs ih =>
    simp only [List.length_cons,List.foldl_cons,pow_succ]
    rw [show R*(10^zs.length*10)=(R*10)*10^zs.length by ring]
    exact ih _ _ (advance_encloses ht h _)

def Rate (u Q p : ℕ) : Prop := 10^p ≤ u^Q ∧ u^Q < 10^(p+1)

/-- If the final normalized mantissa is in [1,10), the supplied digit sequence
certifies the exact decimal order of u^(10^number_of_steps). -/
theorem rate_of_trace (T u Q p : ℕ) (zs : List ℕ) (ht : 0 < T)
    (hQ : 10^zs.length=Q)
    (hv : (trace T u zs).place=p ∧ T ≤ (trace T u zs).lo ∧ (trace T u zs).hi < 10*T) :
    Rate u Q p := by
  let v := trace T u zs
  have h : encloses u Q T v := by
    have h0 : encloses u 1 T ⟨T*u,T*u,0⟩ := by simp [encloses]
    simpa [v,trace,hQ] using fold_encloses ht zs _ _ h0
  have he : v.place=p := hv.1
  obtain ⟨hl,hh⟩ := h
  rw [he] at hl hh
  constructor
  · exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (10^p) hv.2.1).trans hl) ht
  · apply Nat.lt_of_mul_lt_mul_left (a:=T)
    calc
      T*u^Q ≤ v.hi*10^p := hh
      _ < (10*T)*10^p := Nat.mul_lt_mul_of_pos_right hv.2.2 (by positivity)
      _ = T*10^(p+1) := by rw [pow_succ]; ring

/-- Translating the rate by decimal zeros is exact. -/
theorem shift_rate {u Q p : ℕ} (k : ℕ) (hu : Rate u Q p) : Rate (10^k*u) Q (k*Q+p) := by
  unfold Rate at *
  rw [mul_pow, ← pow_mul]
  rw [pow_add, show k*Q+p+1=k*Q+(p+1) by omega,pow_add]
  exact ⟨Nat.mul_le_mul_left _ hu.1,Nat.mul_lt_mul_of_pos_left hu.2 (by positivity)⟩

private theorem commute_power (x a b : ℕ) : (x^a)^b=(x^b)^a := by
  rw [← pow_mul,← pow_mul,mul_comm]

/-- Any compatible exponent belongs to a rational interval with integer endpoints. -/
theorem necessary {d s Q A : ℕ} (hs : 0 < s) (hq : 0 < Q) (ha : Rate d Q A)
    (hw : Width (d^s) d) : A*s < d*Q ∧ d*Q < Q+(A+1)*s := by
  constructor
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    calc
      10^(A*s) = (10^A)^s := pow_mul _ _ _
      _ ≤ (d^Q)^s := Nat.pow_le_pow_left ha.1 _
      _ = (d^s)^Q := commute_power _ _ _
      _ < (10^d)^Q := Nat.pow_lt_pow_left hw.2 hq.ne'
      _ = 10^(d*Q) := (pow_mul _ _ _).symm
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    calc
      10^(d*Q) = (10^d)^Q := pow_mul _ _ _
      _ ≤ (10*d^s)^Q := Nat.pow_le_pow_left hw.1 _
      _ = 10^Q*(d^Q)^s := by rw [mul_pow,commute_power d s Q]
      _ < 10^Q*(10^(A+1))^s := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ha.2 hs.ne') (by positivity)
      _ = 10^(Q+(A+1)*s) := by rw [pow_add (10:ℕ) Q ((A+1)*s),pow_mul]

/-- Two inner comparisons prove the actual width, including strictness at its top. -/
theorem sufficient {d s Q A : ℕ} (hs : 0 < s) (hq : 0 < Q) (ha : Rate d Q A)
    (hl : d*Q ≤ Q+A*s) (hh : (A+1)*s ≤ d*Q) : Width (d^s) d := by
  constructor
  · by_contra! h
    have hc : (10^d)^Q ≤ (10*d^s)^Q := calc
      _ = 10^(d*Q) := (pow_mul _ _ _).symm
      _ ≤ 10^(Q+A*s) := Nat.pow_le_pow_right (by decide) hl
      _ = 10^Q*(10^A)^s := by rw [pow_add,pow_mul]
      _ ≤ 10^Q*(d^Q)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha.1 _)
      _ = (10*d^s)^Q := by rw [mul_pow,commute_power d s Q]
    exact (not_lt_of_ge hc) (Nat.pow_lt_pow_left h hq.ne')
  · by_contra! h
    have hc : (d^s)^Q < (10^d)^Q := calc
      _ = (d^Q)^s := commute_power _ _ _
      _ < (10^(A+1))^s := Nat.pow_lt_pow_left ha.2 hs.ne'
      _ = 10^((A+1)*s) := (pow_mul _ _ _).symm
      _ ≤ 10^(d*Q) := Nat.pow_le_pow_right (by decide) hh
      _ = (10^d)^Q := pow_mul _ _ _
    exact (not_lt_of_ge (Nat.pow_le_pow_left h Q)) hc

end A113010Gap.CoreBounds

