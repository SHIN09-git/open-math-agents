import Two411PrimeCarry

/-! How far the lowest unreduced binomial term reaches for every decimal cut of the root. -/
namespace A113010Gap.Two411.PrimeCarry
open CoreBounds
set_option maxRecDepth 10000
set_option exponentiation.threshold 5000

private theorem transfer_rate {u Q r p m : ℕ} (hQ : 0<Q) (hp : 0<p) (hr : Rate u Q r)
    (hl : m*Q≤r*p) (hh : (r+1)*p≤(m+1)*Q) : 10^m≤u^p ∧ u^p<10^(m+1) := by
  constructor
  · apply (Nat.pow_le_pow_iff_left hQ.ne').mp
    calc
      (10^m)^Q = 10^(m*Q) := (pow_mul _ _ _).symm
      _ ≤ 10^(r*p) := Nat.pow_le_pow_right (by decide) hl
      _ = (10^r)^p := pow_mul _ _ _
      _ ≤ (u^Q)^p := Nat.pow_le_pow_left hr.1 _
      _ = (u^p)^Q := by rw [← pow_mul,← pow_mul,mul_comm]
  · apply (Nat.pow_lt_pow_iff_left hQ.ne').mp
    calc
      (u^p)^Q = (u^Q)^p := by rw [← pow_mul,← pow_mul,mul_comm]
      _ < (10^(r+1))^p := Nat.pow_lt_pow_left hr.2 hp.ne'
      _ = 10^((r+1)*p) := (pow_mul _ _ _).symm
      _ ≤ 10^((m+1)*Q) := Nat.pow_le_pow_right (by decide) hh
      _ = (10^(m+1))^Q := pow_mul _ _ _

/-- The decimal order of 2^p, checked using the existing integer certificate for log_10(2). -/
theorem factor_power_width : 10^9323155172388 ≤ (2:ℕ)^factor ∧
    (2:ℕ)^factor < 10^(9323155172388+1) :=
  transfer_rate (u:=2) (Q:=Qgrid) (r:=rateNumber 2) (p:=factor) (m:=9323155172388)
    (by decide +kernel) (by decide +kernel) (one_digit_rate (by decide) (by decide))
    (by decide +kernel) (by decide +kernel)

private theorem two_power_remainders {e k : ℕ} (hk : 0<k) (hke : k≤e) :
    2^k ≤ (2:ℕ)^e%10^k ∧ 2^k ≤ 10^k-((2:ℕ)^e%10^k) := by
  have hbase : (2:ℕ)^k ∣ 10^k := pow_dvd_pow_of_dvd (by decide : 2∣10) k
  have hroot : (2:ℕ)^k ∣ 2^e := pow_dvd_pow 2 hke
  have hr : (2:ℕ)^k ∣ 2^e%10^k := Nat.dvd_mod_iff hbase |>.mpr hroot
  have hn : (2:ℕ)^e%10^k ≠ 0 := by
    intro hz
    have hv : (5:ℕ) ∣ 2^e := (show (5:ℕ) ∣ 10 by decide).trans
      ((dvd_pow_self 10 hk.ne').trans (Nat.dvd_of_mod_eq_zero hz))
    exact (by decide : ¬(5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hv)
  have hlt := Nat.mod_lt ((2:ℕ)^e) (by positivity : 0<(10:ℕ)^k)
  exact ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hr,
    Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hbase hr)⟩

private theorem reaches {d k p m : ℕ} (hb : 10^m≤(2:ℕ)^p) (hd : 2^k≤d) :
    10^(m*k)≤d^p := by
  calc
    10^(m*k) = (10^m)^k := pow_mul _ _ _
    _ ≤ ((2:ℕ)^p)^k := Nat.pow_le_pow_left hb _
    _ = ((2:ℕ)^k)^p := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ d^p := Nat.pow_le_pow_left hd _

private theorem all_cuts {e k p m : ℕ} (hk : 0<k) (hproper : 10^k≤(2:ℕ)^e)
    (hb : 10^m≤(2:ℕ)^p) :
    10^(m*k) ≤ (2^e%10^k)^p ∧ 10^(m*k) ≤ (10^k-(2^e%10^k))^p := by
  have he := (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
    (hproper.trans (Nat.pow_le_pow_left (by decide : 2≤10) e))
  have h := two_power_remainders hk he
  exact ⟨reaches hb h.1,reaches hb h.2⟩

/-- Both choices, splitting at the preceding or following multiple of 10^k, have a wide low term. -/
theorem root_block_overlap (k : ℕ) (hk : 0<k) (hproper : 10^k≤(2:ℕ)^rootExponent) :
    10^(9323155172388*k) ≤ (2^rootExponent%10^k)^factor ∧
    10^(9323155172388*k) ≤ (10^k-(2^rootExponent%10^k))^factor :=
  all_cuts (e:=rootExponent) (k:=k) (p:=factor) (m:=9323155172388) hk hproper factor_power_width.1

end A113010Gap.Two411.PrimeCarry
