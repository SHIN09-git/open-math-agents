import AdaptivePell
import Mathlib.NumberTheory.LucasPrimality

/-! # A 40-digit prime in the minus-one progression -/

namespace A113609.MinusOne

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def fixedPrime : ℕ := 4230142081893538212272225801613145754999
def pellY : ℕ := 65039542448371653749
def formOrder : ℕ := 54126734555396878100

private theorem factor_mem {ell : ℕ} (hl : ell.Prime) (L : List ℕ)
    (hh : ∀ w ∈ L, Nat.Prime w) (hd : ell ∣ L.prod) : ell ∈ L := by
  induction L with
  | nil => exact False.elim (hl.not_dvd_one (by simpa using hd))
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hl.dvd_mul.mp hd with hx | hs
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl (hh x (by simp))).mp hx))
    · exact List.mem_cons.mpr (Or.inr (ih (fun w hw => hh w (by simp [hw])) hs))

private theorem lucas {n base : ℕ} (L : List ℕ) (hp : ∀ w ∈ L, Nat.Prime w)
    (hf : n-1=L.prod) (h1 : binPow (base : ZMod n) (n-1)=1)
    (hq : ∀ w ∈ L, binPow (base : ZMod n) ((n-1)/w)≠1) : n.Prime := by
  apply lucas_primality n (base : ZMod n)
  · simpa only [binPow_eq] using h1
  · intro ell hl hd
    rw [hf] at hd
    simpa only [binPow_eq] using hq ell (factor_mem hl L hp hd)

private theorem prime_91127 : Nat.Prime 91127 := by
  apply lucas (base := 5) [2, 7, 23, 283]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_146117 : Nat.Prime 146117 := by
  apply lucas (base := 2) [2, 2, 36529]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_661027 : Nat.Prime 661027 := by
  apply lucas (base := 2) [2, 3, 29, 29, 131]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_1114397 : Nat.Prime 1114397 := by
  apply lucas (base := 3) [2, 2, 23, 12113]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_8767021 : Nat.Prime 8767021 := by
  apply lucas (base := 6) [2, 2, 3, 5, 146117]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_146117 | norm_num
  all_goals decide +kernel

private theorem prime_59682239 : Nat.Prime 59682239 := by
  apply lucas (base := 7) [2, 7, 11, 373, 1039]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_190375777 : Nat.Prime 190375777 := by
  apply lucas (base := 15) [2, 2, 2, 2, 2, 3, 3, 661027]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_661027 | norm_num
  all_goals decide +kernel

private theorem prime_14443101839 : Nat.Prime 14443101839 := by
  apply lucas (base := 11) [2, 11, 11, 59682239]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | exact prime_59682239 | norm_num
  all_goals decide +kernel

private theorem prime_3818775505706443 : Nat.Prime 3818775505706443 := by
  apply lucas (base := 2) [2, 3, 3, 1114397, 190375777]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1114397 | exact prime_190375777 | norm_num
  all_goals decide +kernel

private theorem prime_2647438249401450330597536497 : Nat.Prime 2647438249401450330597536497 := by
  apply lucas (base := 5) [2, 2, 2, 2, 3, 14443101839, 3818775505706443]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_14443101839 | exact prime_3818775505706443 | norm_num
  all_goals decide +kernel

private theorem prime_4230142081893538212272225801613145754999 : Nat.Prime 4230142081893538212272225801613145754999 := by
  apply lucas (base := 11) [2, 91127, 8767021, 2647438249401450330597536497]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | exact prime_91127 | exact prime_8767021 | exact prime_2647438249401450330597536497 | norm_num
  all_goals decide +kernel

theorem fixed_prime : fixedPrime.Prime := prime_4230142081893538212272225801613145754999

theorem fixed_pell : fixedPrime ≡ oldMod-1 [MOD oldMod] ∧
    ((fixedPrime : ℤ)+1)^2 - fixedPrime * (pellY : ℤ)^2=1 ∧
    ∀ x y : ℤ, 0<x → 0<y → x^2-fixedPrime*y^2=1 → (pellY : ℤ)≤y :=
  ⟨by decide +kernel, pell_first_near_square (by decide) (by decide)⟩

private structure Batch where
  ell : ℕ
  first : SieveRow
  rest : List SieveRow
  deriving DecidableEq

private def Batch.Valid (s : Batch) : Prop :=
  s.first.Valid fixedPrime s.ell ∧ (∀ c ∈ s.rest, c.Valid fixedPrime s.ell) ∧
  ∀ u ∈ s.first.residues, u=0 ∨ ∃ c ∈ s.rest, u ∉ c.residues


/-- Each row lists q, k, w, e, v and the permitted residues for a modulo ell. -/
private def batches : List Batch :=
  [⟨5, ⟨181, 36, 32, 9, 0, []⟩, []⟩,
    ⟨11, ⟨23, 2, 22, 11, 1, []⟩, []⟩,
    ⟨13, ⟨53, 4, 30, 13, 2, [0]⟩, []⟩,
    ⟨19, ⟨191, 10, 82, 95, 5, [2, 7, 8, 15]⟩, [⟨457, 24, 240, 114, 12, [0, 3, 4, 10, 13, 17, 18]⟩]⟩,
    ⟨23, ⟨47, 2, 46, 23, 1, []⟩, []⟩,
    ⟨29, ⟨59, 2, 58, 29, 1, [5]⟩, [⟨349, 12, 24, 58, 4, [28]⟩]⟩,
    ⟨31, ⟨311, 10, 305, 31, 2, [0]⟩, []⟩,
    ⟨37, ⟨149, 4, 105, 74, 4, [12, 18]⟩, [⟨223, 6, 184, 111, 6, [0, 9, 21]⟩]⟩,
    ⟨41, ⟨83, 2, 82, 41, 1, [36]⟩, [⟨739, 18, 542, 369, 18, [0, 1, 11, 12, 14, 16, 19, 24, 38]⟩]⟩,
    ⟨43, ⟨1033, 24, 135, 43, 1, []⟩, []⟩,
    ⟨47, ⟨283, 6, 239, 47, 1, [5, 12]⟩, [⟨659, 14, 515, 329, 7, [14, 15, 18, 28, 39, 40]⟩]⟩,
    ⟨53, ⟨743, 14, 632, 53, 1, []⟩, []⟩,
    ⟨59, ⟨709, 12, 187, 59, 2, [0]⟩, []⟩,
    ⟨61, ⟨733, 12, 493, 61, 1, []⟩, []⟩,
    ⟨67, ⟨1609, 24, 610, 67, 1, []⟩, []⟩,
    ⟨71, ⟨569, 8, 277, 71, 1, []⟩, []⟩,
    ⟨79, ⟨317, 4, 203, 79, 2, [0, 43]⟩, [⟨1423, 18, 1126, 237, 3, [29, 56]⟩]⟩,
    ⟨83, ⟨167, 2, 166, 83, 1, []⟩, []⟩,
    ⟨89, ⟨179, 2, 178, 89, 1, [53]⟩, [⟨1069, 12, 1035, 267, 3, [21, 35, 70, 73, 79, 80]⟩]⟩,
    ⟨97, ⟨971, 10, 906, 5, 0, []⟩, []⟩,
    ⟨101, ⟨607, 6, 211, 303, 3, [14, 23, 28, 99]⟩, [⟨809, 8, 239, 202, 4, [29, 90]⟩]⟩,
    ⟨103, ⟨619, 6, 367, 309, 3, [23, 46, 94]⟩, [⟨1031, 10, 513, 515, 5, [3]⟩]⟩,
    ⟨107, ⟨643, 6, 466, 321, 3, [25, 31, 69, 86, 87]⟩, [⟨857, 8, 669, 428, 8, [18, 48, 77, 84, 93]⟩]⟩,
    ⟨109, ⟨1091, 10, 801, 545, 10, [0, 6, 66, 69, 73, 74]⟩, [⟨2399, 22, 969, 1199, 22, [0, 12, 13, 15, 41, 48, 50, 57, 90, 104]⟩]⟩,
    ⟨113, ⟨227, 2, 226, 113, 1, [25]⟩, [⟨1583, 14, 1309, 791, 7, [38, 42, 44, 49, 70, 80, 108]⟩]⟩,
    ⟨127, ⟨509, 4, 301, 127, 2, [0]⟩, []⟩,
    ⟨131, ⟨263, 2, 262, 131, 2, [0, 12, 98]⟩, [⟨787, 6, 380, 393, 3, [4, 8, 24]⟩]⟩,
    ⟨157, ⟨1571, 10, 950, 785, 10, [0, 6, 11, 99, 112]⟩, [⟨3769, 24, 2146, 942, 12, [13, 52, 95, 153]⟩]⟩,
    ⟨1289, ⟨2579, 2, 2578, 1289, 2, [0, 1024]⟩, [⟨10313, 8, 10272, 2578, 4, [26, 236, 687]⟩]⟩,
    ⟨10501, ⟨126013, 12, 125356, 21002, 4, [8100]⟩, [⟨189019, 18, 62628, 94509, 18, [0, 1049, 3972, 4106, 8599, 9167, 10011]⟩]⟩,
    ⟨123821, ⟨1485853, 12, 1455274, 742926, 12, [4295, 9178, 24633, 110790]⟩, [⟨2476421, 20, 978731, 1238210, 20, [3088, 4131, 32287, 40734, 49077, 50856, 58161, 69197, 69542, 76883, 86097, 92876, 109668, 118298]⟩]⟩]

local macro "check_sieve_row" : tactic => `(tactic|
  (constructor
   · dsimp only
     norm_num
   · decide +kernel))

private theorem checked : ∀ s ∈ batches, s.Valid := by
  intro s hs
  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨?_, ?_, ?_⟩
     · check_sieve_row
     · intro c hc
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
       all_goals subst c; check_sieve_row
     · decide +kernel)

private def candidates : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 157, 1289, 10501, 123821]

private theorem classified : ∀ ell ∈ candidates, ell=2 ∨
    (ell ∣ fixedPrime+1 ∧ ¬ell^2 ∣ fixedPrime+1) ∨ ∃ s ∈ batches, s.ell=ell := by decide +kernel

private theorem all_possible {ell j : ℕ} (hl : ell.Prime) (hj : 0<j) (hsmall : j≤131)
    (hd : ell ∣ formOrder*j) : ell ∈ candidates := by
  rcases hl.dvd_mul.mp hd with ho | hi
  · let ls : List ℕ := [2, 2, 5, 5, 11, 11, 17, 157, 1289, 10501, 123821]
    have primes : ∀ w ∈ ls, Nat.Prime w := by
      intro w hw
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have mem := factor_mem hl ls primes ((by decide : formOrder=ls.prod) ▸ ho)
    exact (by decide +kernel : ∀ u ∈ ls, u ∈ candidates) ell mem
  · have hle := Nat.le_of_dvd hj hi
    have all : ∀ t : Fin 132, t.val.Prime → t.val ∈ candidates := by decide +kernel
    exact all ⟨ell, by omega⟩ hl

/-- The ideal-class certificate and the reduced-form count supply j. All
exponents are then excluded by the positive Pell point and the verified rows. -/
theorem fixed_excluded {r a b : ℕ} (hr : r.Prime) (ha : 2≤a) (hb : 2≤b)
    (classBound : ∃ j : ℕ, 0<j ∧ j≤131 ∧ 2*b ∣ formOrder*j) : fixedPrime^a+2 ≠ r^b := by
  intro gap
  obtain ⟨j,hj,hsmall,hd⟩ := classBound
  have oa := ClassPell.large_gap_odd_lower fixed_prime hr (by decide) ha hb gap
  obtain ⟨ell,hl,de⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have ndiv : ¬ell∣a := by
    intro h
    have hg := Nat.dvd_gcd h de
    rw [(GeneralGap.exponents_coprime (by decide : 0<fixedPrime) (by omega) gap).gcd_eq_one] at hg
    exact hl.not_dvd_one hg
  rcases classified ell (all_possible hl hj hsmall (de.trans ((dvd_mul_left b 2).trans hd))) with
      rfl | ⟨d,hn⟩ | ⟨s,hs,hse⟩
  · have hne : fixedPrime ≠ r := by
      rintro rfl
      have hd2 := (Nat.dvd_add_right (dvd_pow_self fixedPrime (by omega : a≠0))).mp
        (gap ▸ dvd_pow_self fixedPrime (by omega : b≠0))
      exact (by decide : ¬fixedPrime ∣ 2) hd2
    obtain ⟨i,hi⟩ := oa
    obtain ⟨k,hk⟩ := de
    have ha' : a=2*(i-1)+3 := by omega
    have hb' : b=2*(k-1)+2 := by omega
    exact (by decide : ¬(fixedPrime : ℤ) ∣ pellY)
      (GeneralGap.upper_square_pell fixed_prime hr (by decide) hne (ha' ▸ hb' ▸ gap)
        (by decide : (0:ℤ)<fixedPrime+1) (by decide : (0:ℤ)<pellY) fixed_pell.2.1)
  · have h2 : ell≠2 := by
      rintro rfl
      exact hn (by decide : 2^2 ∣ fixedPrime+1)
    exact hn (prime_square_of_upper (by decide : 0<fixedPrime) hr.one_lt oa (by omega)
      hl (hl.odd_of_ne_two h2) de d gap)
  · subst ell
    obtain ⟨ok,rest,cover⟩ := checked s hs
    rcases cover (a % s.ell) (residue_mem hl ok oa de gap) with z | ⟨c,hc,miss⟩
    · exact ndiv (Nat.dvd_of_mod_eq_zero z)
    · exact miss (residue_mem hl (rest c hc) oa de gap)

end A113609.MinusOne
