import BinomialCarries
import Two411

/-! Base-ten carries for the 30970851100151-th power at the pinned exponent.
All numerical certificates reduce modular powers, never the integer 2^s. -/
namespace A113010Gap.Two411.PrimeCarry
open BinomialCarries

set_option maxRecDepth 10000
set_option exponentiation.threshold 5000

def rootExponent : ℕ := s / factor
local notation "rootHead" => ((2:ℕ)^rootExponent / 10)

private theorem modular_power {b e m d r : ℕ}
    (he : e<2^d) (hc : Certificate.powerMod b m d e=r) : b^e%m=r :=
  (Certificate.powerMod_eq b m d e he).symm.trans hc

theorem root_digit : 2^rootExponent % 10=8 :=
  modular_power (b:=2) (e:=rootExponent) (m:=10) (d:=1358) (by decide +kernel) (by decide +kernel)

private theorem build_power {x p d e u b : ℕ} (hx : x=2^e) (he : e*p=d)
    (hu : u=x/10) (hb : x%10=b) : (10*u+b)^p=2^d := by
  have h : 10*u+b=x := by rw [hu,← hb,add_comm,Nat.mod_add_div]
  rw [h,hx,← pow_mul,he]

theorem actual_power : (10*rootHead+8)^factor=2^s :=
  build_power (x:=2^rootExponent) (p:=factor) (d:=s) (e:=rootExponent) (u:=rootHead) (b:=8)
    rfl (by decide +kernel) rfl root_digit

private theorem quotient_residue {x a p r : ℕ} (ha : a=x/10)
    (hx : x%(10*p)=r) : a%p=r/10 := by
  rw [ha, ← Nat.mod_mul_right_div_self, hx]

theorem root_quotient_mod : rootHead%factor=211383373770 :=
  quotient_residue (x:=2^rootExponent) (a:=rootHead) (p:=factor) (r:=2113833737708) rfl
    (modular_power (b:=2) (e:=rootExponent) (m:=10*factor) (r:=2113833737708) (d:=1358) (by decide +kernel) (by decide +kernel))

private theorem power_below_length {N L : ℕ} (h : (Nat.digits 10 N).length=L) : N<10^L :=
  (Nat.digits_length_le_iff (by decide) N).mp h.le

private theorem total_mod {a b p N L z : ℕ} (hp : p.Prime) (hx : (10*a+b)^p=N)
    (hL : p+1≤L) (hN : N<10^L) (hz : a+b ≡ z [MOD p]) :
    digitSum N + 9*carried a b p L ≡ z [MOD p] := by
  subst N
  rw [full_balance hL hN]
  exact (fermat hp (a+b)).trans hz

private theorem canonical {x y p : ℕ} (hy : y<p) (h : x%p=y) : x ≡ y [MOD p] :=
  h.trans (Nat.mod_eq_of_lt hy).symm

theorem total_checksum :
    digitSum (2^s) + 9*carried rootHead 8 factor coreLength ≡ 211383373778 [MOD factor] :=
  total_mod (a:=rootHead) (b:=8) (p:=factor) (N:=2^s) (L:=coreLength) (z:=211383373778)
    factor_prime actual_power (by decide +kernel) (power_below_length length_exact)
    ((canonical (by decide +kernel) root_quotient_mod).add_right 8)

private theorem zero_test {x c z p t : ℕ} (hg : p.Coprime 9)
    (he : x+9*c ≡ z [MOD p]) (ht : 9*t ≡ z [MOD p]) :
    p ∣ x ↔ c ≡ t [MOD p] := by
  have hh : x+9*c ≡ 0+9*t [MOD p] := by simpa only [zero_add] using he.trans ht.symm
  constructor
  · intro hx
    exact Nat.ModEq.cancel_left_of_coprime hg ((Nat.modEq_zero_iff_dvd.mpr hx).add_left_cancel hh)
  · intro hc
    exact Nat.modEq_zero_iff_dvd.mp ((hc.mul_left 9).add_right_cancel hh)

theorem total_test : factor ∣ digitSum (2^s) ↔
    carried rootHead 8 factor coreLength ≡ 6905898397120 [MOD factor] :=
  zero_test (p:=factor) (t:=6905898397120) (by decide +kernel) total_checksum (by decide +kernel)

private theorem reduced_suffix {b e d m q z : ℕ} (he : e<2^d)
    (hc : Certificate.powerMod b m d e % q=z) : (b^e % m) % q=z := by
  rw [← Certificate.powerMod_eq b m d e he]
  exact hc

theorem suffix_mod : (2^s % 10^4096) % factor=25887879838254 :=
  reduced_suffix (b:=2) (e:=s) (d:=1358) (m:=10^4096) (q:=factor)
    (by decide +kernel) (by decide +kernel)

private theorem boundary_at {a b p N k : ℕ} (hp : p.Prime) (hn : (10*a+b)^p=N)
    (hk : 0<k) (hkp : k≤p) :
    10^k*carry a b p k + N%10^k ≡ b [MOD p] := by
  subst N
  exact boundary_mod hp hk hkp

private theorem solve_affine {p D x t r b y : ℕ} (hg : p.Coprime D)
    (ht : t ≡ r [MOD p]) (h : D*x+t ≡ b [MOD p]) (hc : D*y+r ≡ b [MOD p]) :
    x ≡ y [MOD p] :=
  Nat.ModEq.cancel_left_of_coprime hg (ht.add_right_cancel (h.trans hc.symm))

theorem carry_at_4096 : carry rootHead 8 factor 4096 ≡ 4981383937880 [MOD factor] :=
  solve_affine (p:=factor) (D:=10^4096) (x:=carry rootHead 8 factor 4096)
    (t:=2^s%10^4096) (r:=25887879838254) (b:=8) (y:=4981383937880)
    (by decide +kernel) (canonical (by decide +kernel) suffix_mod)
    (boundary_at factor_prime actual_power (by decide) (by decide +kernel)) (by decide +kernel)

private theorem carried_prefix {a b p N k d u z : ℕ} (hp : p.Prime)
    (hn : (10*a+b)^p=N) (hk : 0<k) (hkp : k≤p)
    (hd : digitSum (N % 10^k)=d) (hu : carry a b p k ≡ u [MOD p]) (hg : p.Coprime 9)
    (hc : 9*z+(d+u) ≡ b [MOD p]) : carried a b p k ≡ z [MOD p] := by
  subst N
  have h := prefix_balance_mod (a:=a) (b:=b) hp hk hkp
  rw [hd,add_comm d,add_assoc] at h
  exact solve_affine hg (hu.add_left d) h hc

theorem first_4096 : carried rootHead 8 factor 4096 ≡ 23534952638295 [MOD factor] :=
  carried_prefix (a:=rootHead) (b:=8) (p:=factor) (N:=2^s) (k:=4096) (d:=18530)
    (u:=4981383937880) (z:=23534952638295) factor_prime actual_power
    (by decide) (by decide +kernel) suffix4096 carry_at_4096 (by decide +kernel) (by decide +kernel)

/-- The first index 4096 contributes the carry into column 4097. -/
def intervalCarry (a b p k L : ℕ) : ℕ := ∑ i ∈ Finset.Ico k L, carry a b p (i+1)

local notation "remainingCarries" => intervalCarry rootHead 8 factor 4096 coreLength

private theorem split_sum {a b p k L : ℕ} (hk : k≤L) :
    carried a b p k + intervalCarry a b p k L = carried a b p L :=
  Finset.sum_range_add_sum_Ico (fun i => carry a b p (i+1)) hk

private theorem remainder_test {p x c lo hi u t v : ℕ} (ht : p ∣ x ↔ c ≡ t [MOD p])
    (h : lo+hi=c) (hl : lo ≡ u [MOD p]) (hz : u+v ≡ t [MOD p]) :
    p ∣ x ↔ hi ≡ v [MOD p] := by
  rw [← h] at ht
  constructor
  · exact fun hh => hl.add_left_cancel ((ht.mp hh).trans hz.symm)
  · exact fun hh => ht.mpr ((hl.add hh).trans hz)

theorem remaining_test : factor ∣ digitSum (2^s) ↔
    remainingCarries ≡ 14341796858976 [MOD factor] :=
  remainder_test (p:=factor) (x:=digitSum (2^s)) (c:=carried rootHead 8 factor coreLength)
    (lo:=carried rootHead 8 factor 4096) (hi:=remainingCarries)
    (u:=23534952638295) (t:=6905898397120) (v:=14341796858976)
    total_test (split_sum (a:=rootHead) (b:=8) (p:=factor) (by decide +kernel : 4096≤coreLength))
    first_4096 (by decide +kernel)

theorem exclude_if_residue_differs
    (h : ¬ remainingCarries ≡ 14341796858976 [MOD factor]) :
    ¬ ∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^411*2 := by
  intro hf
  apply h
  apply remaining_test.mp
  rw [fixed_iff.mp hf]
  exact factor_data.1

end A113010Gap.Two411.PrimeCarry
