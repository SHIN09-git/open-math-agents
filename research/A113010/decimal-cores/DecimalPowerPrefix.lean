import CorePowerBounds

/-! Outward-rounded integer bounds for the leading digits of a power of two. -/
namespace A113010Gap.DecimalPowerPrefix
open CoreBounds

def stepWith (T : ℕ) (v : Frame) (bit d : ℕ) : Frame :=
  let den := T*10^d
  ⟨2^bit*v.lo^2/den, 2^bit*v.hi^2/den+1, v.place*2+d⟩

def step (T : ℕ) (v : Frame) (bit : ℕ) : Frame :=
  let high := 2^bit*v.hi^2
  stepWith T v bit (if 100*T^2 ≤ high then 2 else if 10*T^2 ≤ high then 1 else 0)

private theorem stepWith_encloses {r T : ℕ} {v : Frame} (ht : 0<T)
    (h : encloses 2 r T v) (bit d : ℕ) : encloses 2 (r*2+bit) T (stepWith T v bit d) := by
  let den := T*10^d
  have hd : 0<den := by dsimp [den]; positivity
  have hlo := Nat.div_mul_le_self (2^bit*v.lo^2) den
  have hhi : 2^bit*v.hi^2 ≤ (2^bit*v.hi^2/den+1)*den :=
    (Nat.lt_mul_div_succ _ hd).le.trans_eq (mul_comm _ _)
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=T) _ ht
    calc
      _ = (2^bit*v.lo^2/den*den)*(10^v.place)^2 := by
        dsimp [stepWith,den]; rw [pow_add,pow_mul]; ring
      _ ≤ (2^bit*v.lo^2)*(10^v.place)^2 := Nat.mul_le_mul_right _ hlo
      _ = 2^bit*(v.lo*10^v.place)^2 := by ring
      _ ≤ 2^bit*(T*2^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 2)
      _ = _ := by rw [pow_add,pow_mul]; ring
  · apply Nat.le_of_mul_le_mul_right (c:=T) _ ht
    calc
      _ = 2^bit*(T*2^r)^2 := by rw [pow_add,pow_mul]; ring
      _ ≤ 2^bit*(v.hi*10^v.place)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2 2)
      _ = (2^bit*v.hi^2)*(10^v.place)^2 := by ring
      _ ≤ (2^bit*v.hi^2/den+1)*den*(10^v.place)^2 := Nat.mul_le_mul_right _ hhi
      _ = _ := by dsimp [stepWith,den]; rw [pow_add,pow_mul]; ring

def run (T : ℕ) : ℕ → ℕ → Frame
  | 0, _ => ⟨T,T,0⟩
  | j+1, e => step T (run T j (e/2)) (e%2)

theorem run_encloses {T : ℕ} (ht : 0<T) (j e : ℕ) (he : e<2^j) :
    encloses 2 e T (run T j e) := by
  induction j generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    subst e
    simp [run,encloses]
  | succ j ih =>
    rw [pow_succ] at he
    have h := ih (e/2) (by omega)
    have h' : e/2*2+e%2=e := by omega
    have hh := stepWith_encloses ht h (e%2)
      (if 100*T^2 ≤ 2^(e%2)*(run T j (e/2)).hi^2 then 2
       else if 10*T^2 ≤ 2^(e%2)*(run T j (e/2)).hi^2 then 1 else 0)
    rw [h'] at hh
    exact hh

theorem quotient_from_frame {N T cut shift P : ℕ} {v : Frame} (ht : 0<T)
    (h : v.lo*10^v.place ≤ T*N ∧ T*N ≤ v.hi*10^v.place) (hp : v.place=cut+shift)
    (hl : P*T≤v.lo*10^shift) (hu : v.hi*10^shift<(P+1)*T) :
    N/10^cut=P := by
  obtain ⟨h1,h2⟩ := h
  rw [hp,pow_add] at h1 h2
  have hd : 0<(10:ℕ)^cut := by positivity
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).2
    apply Nat.lt_of_mul_lt_mul_left (a:=T)
    calc
      T*N ≤ v.hi * (10^cut * 10^shift) := h2
      _ = (v.hi*10^shift)*10^cut := by ring
      _ < ((P+1)*T)*10^cut := Nat.mul_lt_mul_of_pos_right hu hd
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring
  · apply (Nat.le_div_iff_mul_le hd).2
    apply Nat.le_of_mul_le_mul_right (c:=T) _ ht
    calc
      _ = (P*T)*10^cut := by ring
      _ ≤ (v.lo*10^shift)*10^cut := Nat.mul_le_mul_right _ hl
      _ = v.lo*(10^cut*10^shift) := by ring
      _ ≤ T*N := h1
      _ = _ := by ring

end A113010Gap.DecimalPowerPrefix
