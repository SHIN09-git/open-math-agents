import EndpointDigits
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-! Exact decimal carries of the unnormalised binomial expansion (10a+b)^n. -/
namespace A113010Gap.BinomialCarries
open Finset

def coeff (a b n i : ℕ) := a^i * b^(n-i) * n.choose i

/-- Evaluation of just the columns with indices strictly less than k. -/
def initial (a b n t k : ℕ) := ∑ i ∈ range k, coeff a b n i * t^i

/-- The integer carried from columns 0,...,k-1 into column k. -/
def carry (a b n k : ℕ) := initial a b n 10 k / 10^k

/-- The amounts carried across the first k boundaries, with multiplicity. -/
def carried (a b n k : ℕ) := ∑ i ∈ range k, carry a b n (i+1)

private theorem initial_succ (a b n t k : ℕ) :
    initial a b n t (k+1) = initial a b n t k + coeff a b n k * t^k :=
  sum_range_succ _ _

theorem full_initial {a b n t k : ℕ} (hk : n+1 ≤ k) :
    initial a b n t k = (t*a+b)^n := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [add_pow]
    unfold initial
    apply sum_congr rfl
    intro i hi
    simp only [coeff,mul_pow,Nat.cast_id]
    ring
  | succ j hj ih =>
    rw [initial_succ,ih]
    simp [coeff,Nat.choose_eq_zero_of_lt (show n<j by omega)]

private theorem prefix_extends {a b n k j : ℕ} (hj : k≤j) :
    initial a b n 10 j ≡ initial a b n 10 k [MOD 10^k] := by
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [initial_succ]
    have hd : 10^k ∣ coeff a b n j * 10^j :=
      (pow_dvd_pow 10 hj).trans (dvd_mul_left _ _)
    simpa only [Nat.add_zero] using ih.add (Nat.modEq_zero_iff_dvd.mpr hd)

theorem prefix_mod (a b n k : ℕ) :
    initial a b n 10 k % 10^k = (10*a+b)^n % 10^k := by
  have h := prefix_extends (a:=a) (b:=b) (n:=n) (k:=k) (j:=n+1+k) (by omega)
  rw [full_initial (by omega)] at h
  exact h.symm

theorem column (a b n k : ℕ) :
    (10*a+b)^n / 10^k % 10 + 10*carry a b n (k+1) = carry a b n k + coeff a b n k := by
  have hp : 0 < (10:ℕ)^k := by positivity
  have hD : initial a b n 10 (k+1) / 10^k = carry a b n k + coeff a b n k := by
    rw [initial_succ,Nat.add_mul_div_right _ _ hp,carry]
  have hq : carry a b n (k+1) = (carry a b n k + coeff a b n k)/10 := by
    rw [carry,pow_succ,← Nat.div_div_eq_div_mul,hD]
  have hd : (10*a+b)^n / 10^k % 10 = (carry a b n k + coeff a b n k)%10 := by
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, ← prefix_mod,
        pow_succ,Nat.mod_mul_right_div_self,hD]
  rw [hd,hq]
  exact Nat.mod_add_div _ _

private theorem small_digit {x : ℕ} (hx : x<10) : digitSum x=x := by
  interval_cases x <;> decide

private theorem extend_digits (N k : ℕ) :
    digitSum (N % 10^(k+1)) = digitSum (N % 10^k) + N/10^k%10 := by
  have h := digitSum_split (N % 10^(k+1)) k
  rw [pow_succ,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,small_digit (Nat.mod_lt _ (by decide))] at h
  exact h.symm

/-- The extra boundary carry is needed when only a prefix of columns is added. -/
theorem balance (a b n k : ℕ) :
    digitSum ((10*a+b)^n % 10^k) + 9*carried a b n k + carry a b n k =
      initial a b n 1 k := by
  induction k with
  | zero => simp [carried,carry,initial,digitSum,Nat.mod_one]
  | succ k ih =>
    have h := column a b n k
    have hc : carried a b n (k+1)=carried a b n k + carry a b n (k+1) := sum_range_succ _ _
    rw [initial_succ,one_pow,Nat.mul_one,hc,extend_digits]
    omega

theorem full_balance {a b n L : ℕ} (hl : n+1≤L) (hw : (10*a+b)^n < 10^L) :
    digitSum ((10*a+b)^n) + 9*carried a b n L = (a+b)^n := by
  have h := balance a b n L
  have hz : carry a b n L = 0 := by
    rw [carry,full_initial hl,Nat.div_eq_of_lt hw]
  simpa only [Nat.mod_eq_of_lt hw,hz,Nat.add_zero,full_initial hl,one_mul] using h

theorem after_coefficients {a b n k : ℕ} (hk : n+1≤k) :
    carry a b n k = (10*a+b)^n / 10^k := by
  rw [carry,full_initial hk]

theorem fermat {p : ℕ} (hp : p.Prime) (x : ℕ) : x^p ≡ x [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow,ZMod.pow_card]

/-- Below the p-th column only the units term survives modulo the prime. -/
theorem short_initial {a b p t k : ℕ} (hp : p.Prime) (hk : 0<k) (hk' : k≤p) :
    initial a b p t k ≡ b [MOD p] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction j with
  | zero => simpa [initial,coeff] using fermat hp b
  | succ j ih =>
    rw [initial_succ]
    have hj : j+1<p := by omega
    have hd := hp.dvd_choose_self (show j+1 ≠ 0 by omega) hj
    have hcoeff : p ∣ coeff a b p (j+1) * t^(j+1) :=
      (hd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    simpa only [Nat.add_zero] using (ih (by omega) (by omega)).add (Nat.modEq_zero_iff_dvd.mpr hcoeff)

theorem boundary_mod {a b p k : ℕ} (hp : p.Prime) (hk : 0<k) (hk' : k≤p) :
    10^k*carry a b p k + ((10*a+b)^p % 10^k) ≡ b [MOD p] := by
  have h := short_initial (a:=a) (b:=b) (t:=10) hp hk hk'
  rw [← prefix_mod,carry,add_comm,Nat.mod_add_div]
  exact h

theorem prefix_balance_mod {a b p k : ℕ} (hp : p.Prime) (hk : 0<k) (hk' : k≤p) :
    digitSum ((10*a+b)^p % 10^k) + 9*carried a b p k + carry a b p k ≡ b [MOD p] := by
  rw [balance]
  exact short_initial hp hk hk'

end A113010Gap.BinomialCarries
