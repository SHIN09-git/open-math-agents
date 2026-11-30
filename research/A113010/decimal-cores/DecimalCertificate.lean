import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! Executable arithmetic used by the endpoint digit-sum checks. -/
namespace A113010Gap.Certificate

/-- Binary powering with reduction after each squaring. The large base is never
raised to the full exponent before reduction. -/
def powerMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | depth+1, e =>
    if e=0 then 1 % m else
    let a := powerMod b m depth (e/2)
    let a2 := a*a % m
    if e%2=0 then a2 else a2*b % m

theorem powerMod_eq (b m depth e : ℕ) (he : e < 2^depth) :
    powerMod b m depth e = b^e % m := by
  induction depth generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    simp [this, powerMod]
  | succ depth ih =>
    by_cases hz : e=0
    · simp [hz, powerMod]
    have hh : e/2 < 2^depth := by rw [pow_succ] at he; omega
    simp only [powerMod, if_neg hz, ih _ hh]
    have hsq : (b^(e/2) % m) * (b^(e/2) % m) % m = b^(e/2+e/2) % m := by
      rw [pow_add, ← Nat.mul_mod]
    rw [hsq]
    split
    next h => rw [show e/2+e/2=e by omega]
    next h =>
      rw [Nat.mod_mul_mod, ← pow_succ, show e/2+e/2+1=e by omega]

/-- A lookup table for the digit sum of four decimal digits, including leading zeros. -/
def fourDigitTable : Array ℕ :=
  Array.ofFn (fun i : Fin 10000 => (Nat.digits 10 i.val).sum)

def fourDigits (n : ℕ) : ℕ := fourDigitTable[n]?.getD 0

theorem fourDigits_eq {n : ℕ} (hn : n < 10000) :
    fourDigits n = (Nat.digits 10 n).sum := by
  simp [fourDigits, fourDigitTable, Array.getElem?_eq_getElem, hn]

/-- The pair consists of a decimal power and the function that sums digits up to that
capacity. The preceding powers and functions are shared by both recursive branches. -/
def sumPlan : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (10000, fourDigits)
  | h+1 =>
    let (m, count) := sumPlan h
    (m*m, fun n => if n = 0 then 0 else count (n%m) + count (n/m))

/-- The runnable certificate. The decimal capacity is 4*2^height digits. -/
def suffixValue (a e k height : ℕ) : ℕ :=
  (sumPlan height).2 (powerMod a (10^k) 32 e)

end A113010Gap.Certificate
