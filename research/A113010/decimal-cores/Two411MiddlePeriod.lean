import PowerMiddle
import Mathlib.GroupTheory.OrderOfElement

/-! The first base-five truncation with no repeated state inside M. -/
namespace A113010Gap.Two411.MiddlePeriod
open PowerMiddle
set_option maxRecDepth 12000
set_option exponentiation.threshold 6000

private theorem no_one {q e d : ℕ} (hq : 1<q) (he : e<2^d)
    (hc : Certificate.powerMod 2 q d e≠1) : (2:ZMod q)^e≠1 := by
  intro h
  have hn : (2:ℕ)^e ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h)
  apply hc
  rw [Certificate.powerMod_eq _ _ _ _ he]
  exact Eq.trans hn (Nat.mod_eq_of_lt hq)

private theorem order_test {q h : ℕ} (h1 : (2:ZMod q)^(4*5^h)=1)
    (h2 : (2:ZMod q)^((4*5^h)/2)≠1) (h5 : (2:ZMod q)^((4*5^h)/5)≠1) :
    orderOf (2:ZMod q)=4*5^h := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) h1
  intro f hf hd
  rcases hf.dvd_mul.mp hd with h|h
  · have hd2 : f ∣ 2 := hf.dvd_of_dvd_pow (n:=2) (by simpa using h)
    have eq := (Nat.prime_dvd_prime_iff_eq hf Nat.prime_two).mp hd2
    simpa only [eq] using h2
  · have eq := (Nat.prime_dvd_prime_iff_eq hf (by decide : Nat.Prime 5)).mp (hf.dvd_of_dvd_pow h)
    simpa only [eq] using h5

/-- Multiplicative order of two in the residue ring with the indicated modulus. -/
noncomputable def orderOfTwo (q : ℕ) : ℕ := orderOf (2:ZMod q)

theorem order585 : orderOfTwo (5^585)=4*5^584 :=
  order_test (q:=5^585) (h:=584)
    (cast_power_cert (b:=2) (e:=4*5^584) (d:=1370) (z:=1) (by decide +kernel) (by decide +kernel))
    (no_one (q:=5^585) (e:=(4*5^584)/2) (d:=1370) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (no_one (q:=5^585) (e:=(4*5^584)/5) (d:=1370) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem distinct {q e i j P : ℕ} (he : j≤e) (hij : i<j) (hgap : j-i<P)
    (hP : orderOf (2:ZMod q)=P) :
    (2:ℕ)^(e-i)%q≠2^(e-j)%q := by
  intro h
  have ho : 0<orderOf (2:ZMod q) := by omega
  have eq : (2:ZMod q)^(e-i)=(2:ZMod q)^(e-j) := by
    have hh := (ZMod.natCast_eq_natCast_iff ((2:ℕ)^(e-i)) (2^(e-j)) q).mpr h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  have c := ((orderOf_pos_iff.mp ho).pow_eq_pow_iff_modEq).mp eq
  rw [hP,show e-i=(e-j)+(j-i) by omega] at c
  have c' : (e-j)+(j-i) ≡ (e-j)+0 [MOD P] := by simpa only [add_zero] using c
  have hd := Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl (e-j)).add_left_cancel c')
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hd
  omega

private theorem layer_at {e h j : ℕ} (hj : h≤j) :
    remFive e j % 5^h = 2^(e-j)%5^h := Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 hj)

theorem distinct585 (i j : ℕ) (hlo : 4097 ≤ i) (hij : i < j) (hhi : j ≤ coreLength-1024) :
    remFive s i % 5^585 ≠ remFive s j % 5^585 := by
  rw [layer_at (by omega : 585 ≤ i),layer_at (by omega : 585 ≤ j)]
  have he : coreLength-1024 ≤ s := by decide +kernel
  have hsize : coreLength-1024-4096 < 4*5^584 := by decide +kernel
  exact distinct (hhi.trans he) hij (by omega) order585

private theorem repeats_after {q e j T : ℕ} (he : j+T≤e) (ht : (2:ZMod q)^T=1) :
    (2:ℕ)^(e-j)%q=2^(e-(j+T))%q := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [show e-j=(e-(j+T))+T by omega,pow_add,ht,mul_one]

theorem repeats584 :
    4097+4*5^583≤coreLength-1024 ∧
    remFive s 4097%5^584=remFive s (4097+4*5^583)%5^584 := by
  refine ⟨by decide +kernel,?_⟩
  rw [layer_at (by decide : 584≤4097),layer_at (by decide +kernel : 584≤4097+4*5^583)]
  exact repeats_after (q:=5^584) (e:=s) (j:=4097) (T:=4*5^583) (by decide +kernel)
    (cast_power_cert (b:=2) (e:=4*5^583) (d:=1370) (z:=1) (by decide +kernel) (by decide +kernel))

end A113010Gap.Two411.MiddlePeriod
