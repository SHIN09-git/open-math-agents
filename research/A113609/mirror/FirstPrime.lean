import MirrorRange
import Mathlib.NumberTheory.LucasPrimality

/-! The least lower prime in the progression and the finite exponent-divisor check. -/
namespace A113609.Mirror
open MinusOne
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def firstP : ℕ := 107071350799735077978085385868344940547886279
def classOrder : ℕ := 6923184157623555300012
private abbrev bigFactor : ℕ := 3539460203284026227

private theorem divisor_in {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ e∈L, Nat.Prime e) (hd : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using hd))
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun e he => hp e (by simp [he])) h))

private theorem lucasList {n base : ℕ} (L : List ℕ) (hp : ∀ q∈L, Nat.Prime q)
    (fac : n-1=L.prod) (one : binPow (base:ZMod n) (n-1)=1)
    (test : ∀ q∈L, binPow (base:ZMod n) ((n-1)/q)≠1) : n.Prime := by
  apply lucas_primality n (base:ZMod n)
  · simpa only [binPow_eq] using one
  · intro q hq hd
    rw [fac] at hd
    simpa only [binPow_eq] using test q (divisor_in hq L hp hd)

private theorem prime_783719 : Nat.Prime 783719 := by
  apply lucasList (base := 19) [2, 13, 43, 701]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_290897 : Nat.Prime 290897 := by
  apply lucasList (base := 3) [2, 2, 2, 2, 18181]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_5015593130747 : Nat.Prime 5015593130747 := by
  apply lucasList (base := 2) [2, 11, 783719, 290897]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_783719 | exact prime_290897 | norm_num
  all_goals decide +kernel

private theorem prime_4351621 : Nat.Prime 4351621 := by
  apply lucasList (base := 2) [2, 2, 3, 5, 7, 13, 797]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_128951 : Nat.Prime 128951 := by
  apply lucasList (base := 7) [2, 5, 5, 2579]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_257903 : Nat.Prime 257903 := by
  apply lucasList (base := 5) [2, 128951]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl <;> first | exact prime_128951 | norm_num
  all_goals decide +kernel

private theorem prime_37946300003 : Nat.Prime 37946300003 := by
  apply lucasList (base := 2) [2, 13, 5659, 257903]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_257903 | norm_num
  all_goals decide +kernel

private theorem prime_10673847340542588035975194756537 : Nat.Prime 10673847340542588035975194756537 := by
  apply lucasList (base := 5) [2, 2, 2, 3, 17, 109, 151, 937, 10273, 4351621, 37946300003]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_4351621 | exact prime_37946300003 | norm_num
  all_goals decide +kernel

private theorem prime_107071350799735077978085385868344940547886279 : Nat.Prime 107071350799735077978085385868344940547886279 := by
  apply lucasList (base := 19) [2, 5015593130747, 10673847340542588035975194756537]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_5015593130747 | exact prime_10673847340542588035975194756537 | norm_num
  all_goals decide +kernel

private theorem prime_27454139 : Nat.Prime 27454139 := by
  apply lucasList (base := 2) [2, 71, 397, 487]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_86939 : Nat.Prime 86939 := by
  apply lucasList (base := 2) [2, 17, 2557]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | norm_num
  all_goals decide +kernel

private theorem prime_1217147 : Nat.Prime 1217147 := by
  apply lucasList (base := 2) [2, 7, 86939]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_86939 | norm_num
  all_goals decide +kernel

private theorem prime_3539460203284026227 : Nat.Prime 3539460203284026227 := by
  apply lucasList (base := 2) [2, 211, 251, 27454139, 1217147]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_27454139 | exact prime_1217147 | norm_num
  all_goals decide +kernel

private theorem prime_127420567318224944173 : Nat.Prime 127420567318224944173 := by
  apply lucasList (base := 2) [2, 2, 3, 3, 3539460203284026227]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_3539460203284026227 | norm_num
  all_goals decide +kernel

private theorem prime_240683293823313783437 : Nat.Prime 240683293823313783437 := by
  apply lucasList (base := 2) [2, 2, 17, 3539460203284026227]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_3539460203284026227 | norm_num
  all_goals decide +kernel

theorem first_prime : firstP.Prime := prime_107071350799735077978085385868344940547886279
theorem first_residue : firstP=9*K-1 ∧ firstP ≡ K-1 [MOD K] := by decide

/-- Each smaller positive multiplier has a certified proper divisor. -/
theorem first_least {p : ℕ} (hp : p.Prime) (hc : p ≡ K-1 [MOD K]) : firstP≤p := by
  have dp := Nat.modEq_zero_iff_dvd.mp ((hc.add_right 1).trans (by decide : K-1+1 ≡ 0 [MOD K]))
  obtain ⟨i,hi⟩ := dp
  by_contra! hs
  have bound : 0 < i ∧ i<9 := by
    rw [modulus_value] at hi
    change p<107071350799735077978085385868344940547886279 at hs
    omega
  let factors : List ℕ := [1,229963,23518513,131,64375098497,173,193,653,37]
  have cert : ∀ j : Fin 9, j.val≠0 → let d:=factors[j.val]!
      1<d ∧ d<K*j.val-1 ∧ d∣K*j.val-1 := by decide +kernel
  obtain ⟨d1,ds,dd⟩ := cert ⟨i,bound.2⟩ bound.1.ne'
  have hx : K*i-1=p := by omega
  rw [hx] at ds dd
  rcases (Nat.dvd_prime hp).mp dd with h | h <;> omega

private structure Batch where
  ell : ℕ
  first : SieveRow
  rest : List SieveRow
  deriving DecidableEq

private def Batch.Valid (s : Batch) : Prop :=
  s.first.Valid firstP s.ell ∧ (∀ c∈s.rest, c.Valid firstP s.ell) ∧
  ∀ u∈s.first.residues, u=0 ∨ ∃ c∈s.rest, u∉c.residues

private def batches : List Batch :=
[⟨3, ⟨157, 52, 125, 2, 0, []⟩, []⟩,
   ⟨19, ⟨229, 12, 140, 114, 12, [2, 3, 4, 7, 8, 12]⟩, [⟨191, 10, 82, 95, 10, [0, 1, 6, 7, 10, 11, 18]⟩, ⟨419, 22, 119, 209, 11, [0, 1, 2, 5, 11, 14, 15]⟩]⟩,
   ⟨23, ⟨47, 2, 46, 23, 1, []⟩, []⟩,
   ⟨29, ⟨59, 2, 58, 29, 2, [0, 3]⟩, [⟨233, 8, 221, 116, 8, [5, 9, 25, 26, 27]⟩]⟩,
   ⟨37, ⟨149, 4, 105, 74, 4, [34, 35]⟩, [⟨223, 6, 184, 111, 6, [0, 23, 31]⟩]⟩,
   ⟨43, ⟨431, 10, 315, 43, 1, [10, 19]⟩, [⟨173, 4, 80, 86, 4, [16, 26, 36]⟩]⟩,
   ⟨47, ⟨283, 6, 239, 47, 1, [6, 26]⟩, [⟨941, 20, 66, 235, 10, [0, 1, 3, 14]⟩]⟩,
   ⟨53, ⟨107, 2, 106, 53, 2, [0, 33]⟩, [⟨743, 14, 632, 371, 7, [1, 4, 43, 51]⟩]⟩,
   ⟨59, ⟨709, 12, 187, 59, 1, [42]⟩, [⟨827, 14, 337, 413, 14, [0, 8, 13, 27, 36, 38, 45, 48, 57]⟩]⟩,
   ⟨67, ⟨269, 4, 187, 67, 1, [42, 52]⟩, [⟨1877, 28, 1100, 938, 28, [2, 3, 5, 10, 18, 20, 21, 23, 26, 40, 43, 47, 50, 60, 61, 65, 66]⟩]⟩,
   ⟨71, ⟨853, 12, 235, 142, 4, [69]⟩, [⟨1279, 18, 994, 639, 9, [5, 18, 29, 38, 47, 49, 57, 59]⟩]⟩,
   ⟨73, ⟨293, 4, 138, 73, 2, [0, 67]⟩, [⟨439, 6, 268, 219, 6, [0, 18, 56]⟩]⟩,
   ⟨79, ⟨317, 4, 203, 79, 1, []⟩, []⟩,
   ⟨83, ⟨167, 2, 166, 83, 2, [0, 41, 59]⟩, [⟨499, 6, 140, 249, 6, [0, 50, 70]⟩]⟩,
   ⟨89, ⟨179, 2, 178, 89, 1, [16]⟩, [⟨1069, 12, 1035, 267, 6, [0, 24, 63]⟩]⟩,
   ⟨101, ⟨809, 8, 239, 101, 1, [95]⟩, [⟨607, 6, 211, 303, 3, [32, 64, 67, 82]⟩]⟩,
   ⟨103, ⟨1031, 10, 513, 103, 1, []⟩, []⟩,
   ⟨107, ⟨857, 8, 669, 428, 8, [19, 55, 60, 74, 97]⟩, [⟨1499, 14, 185, 749, 14, [0, 3, 9, 16, 28, 39, 47, 76]⟩]⟩,
   ⟨109, ⟨1091, 10, 801, 545, 10, [0, 46, 51, 70, 93, 95]⟩, [⟨2399, 22, 969, 1199, 11, [3, 28, 34, 35, 43, 57, 64, 67, 81, 91, 94, 106, 107]⟩]⟩,
   ⟨113, ⟨227, 2, 226, 113, 1, [85]⟩, [⟨1583, 14, 1309, 791, 14, [0, 49, 50, 66, 70, 76, 98, 101]⟩]⟩,
   ⟨127, ⟨509, 4, 301, 254, 4, [32, 60, 86, 107]⟩, [⟨2287, 18, 129, 381, 6, [0, 46, 75, 122]⟩]⟩,
   ⟨131, ⟨787, 6, 380, 131, 2, [0, 39]⟩, [⟨263, 2, 262, 131, 2, [0, 10, 38]⟩]⟩,
   ⟨137, ⟨823, 6, 649, 411, 3, [16, 28, 32]⟩, [⟨1097, 8, 486, 274, 4, [46, 83, 113, 134]⟩]⟩,
   ⟨139, ⟨557, 4, 118, 139, 2, [0]⟩, []⟩,
   ⟨149, ⟨2683, 18, 1809, 149, 2, [0]⟩, []⟩,
   ⟨157, ⟨1571, 10, 950, 785, 10, [0, 16, 37, 107, 134]⟩, [⟨3769, 24, 2146, 1884, 24, [6, 12, 32, 41, 88, 91, 105, 110, 122]⟩]⟩,
   ⟨163, ⟨2609, 16, 1866, 326, 4, []⟩, []⟩,
   ⟨167, ⟨2339, 14, 190, 1169, 7, [14, 37, 50, 68, 72, 76, 149, 164]⟩, [⟨8017, 48, 3806, 1336, 16, [10, 33, 96, 98, 118, 124, 131, 133, 139, 154]⟩]⟩,
   ⟨173, ⟨347, 2, 346, 173, 1, [110]⟩, [⟨1039, 6, 141, 519, 3, [100, 124, 135, 154]⟩]⟩,
   ⟨179, ⟨359, 2, 358, 179, 1, []⟩, []⟩,
   ⟨3539460203284026227, ⟨127420567318224944173, 36, 119946675675785233154, 31855141829556236043, 9, [127519911558616015, 218568555461716789, 367350476929594238, 406116638814560577, 611951227492820064, 685059895134436524, 1223902454985640128, 1961776972728156337, 2417889222455351152, 2702885831967898487, 2846806665003439964, 2975805770268020440, 2997796899653025377, 3003324727338029239]⟩, [⟨240683293823313783437, 68, 165260751660785083850, 120341646911656891718, 68, [41800097612951212, 156070740509487787, 278380000259809293, 382831933860722312, 430602561790428521, 517859890794556653, 552981860769278618, 578176828379224232, 638121697058371413, 669391714599950061, 700143057824067607, 770179055047208623, 804205754056787735, 941139434548104643, 1021698004438023581, 1044152852446491184, 1140923684463292434, 1196714510543458080, 1541391014215136889, 1599266520454371443, 1727139514190070846, 1821262354627541767, 1855753807085734264, 2021101530200477748, 2061274282611151027, 2084268959413759834, 2159029435025453809, 2279740231830551152, 2426660046970551481, 2906085798392994081, 3047404617030172971, 3052951814074767891, 3061331242288084735, 3468297481909424918]⟩]⟩]

local macro "first_row" : tactic => `(tactic|
  (constructor
   · dsimp only
     first | exact prime_127420567318224944173 | exact prime_240683293823313783437 | norm_num
   · decide +kernel))

private theorem checked : ∀ s∈batches, s.Valid := by
  intro s hs
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨?_,?_,?_⟩
     · first_row
     · intro c hc
       simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
       all_goals first | subst c; first_row | rcases hc with rfl | rfl <;> first_row
     · decide +kernel)

private def covered (q : ℕ) : Prop := q=2 ∨
    (q∣firstP+1 ∧ ¬q^2∣firstP+1) ∨ ∃ s∈batches, s.ell=q

private instance (q : ℕ) : Decidable (covered q) := by unfold covered; infer_instance

private theorem covers_all {ell j : ℕ} (hl : ell.Prime) (hj : 0<j) (hj' : j≤180)
    (hd : ell∣classOrder*j) : covered ell := by
  have small : ∀ e : Fin 181, e.val.Prime → covered e.val := by decide +kernel
  rcases hl.dvd_mul.mp hd with hh | hh
  · let L : List ℕ := [2,2,3,163,bigFactor]
    have hL : ∀ e∈L, e.Prime := by
      intro e he
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> first | exact prime_3539460203284026227 | norm_num
    have mem := divisor_in hl L hL ((by decide : classOrder=L.prod) ▸ hh)
    exact (by decide +kernel : ∀ e∈L, covered e) ell mem
  · exact small ⟨ell,by have := Nat.le_of_dvd hj hh; omega⟩ hl

/-- The form-order certificate and the reduced-form bound supply the class index.
No upper bound on r or either exponent enters the congruence check. -/
theorem first_excluded {r a b : ℕ} (hr : r.Prime) (ha : 2≤a) (hb : 2≤b) (ob : Odd b)
    (index : ∃ j : ℕ, 0<j ∧ j≤180 ∧ 2*b∣classOrder*j) : firstP^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower first_prime hr (by decide) ha hb gap
  obtain ⟨j,hj,small,hd⟩ := index
  obtain ⟨ell,hl,d⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have nd : ¬ell∣a := fun h => hl.not_dvd_one
    ((GeneralGap.exponents_coprime first_prime.pos (by omega) gap).gcd_eq_one ▸ Nat.dvd_gcd h d)
  rcases covers_all hl hj small (d.trans ((dvd_mul_left b 2).trans hd)) with h2 | ⟨hit,miss⟩ | ⟨s,hs,he⟩
  · subst ell; exact (Nat.not_even_iff_odd.mpr ob) (even_iff_two_dvd.mpr d)
  · have ne : ell≠2 := by
      rintro rfl; exact miss (by decide : 2^2∣firstP+1)
    exact miss (prime_square_of_upper first_prime.pos hr.one_lt oa (by omega) hl
      (hl.odd_of_ne_two ne) d hit gap)
  · subst ell
    obtain ⟨ok,rest,last⟩ := checked s hs
    rcases last _ (residue_mem hl ok oa d gap) with z | ⟨c,hc,no⟩
    · exact nd (Nat.dvd_of_mod_eq_zero z)
    · exact no (residue_mem hl (rest c hc) oa d gap)


private def squareMod (j : ℕ) : ℕ := if j=1 then 20143 else 751

/-- Two period-three tests also exclude squares, for every lower exponent. -/
theorem first_no_square (a x : ℕ) : firstP^a+2 ≠ x^2 := by
  intro gap
  let j : Fin 3 := ⟨a%3,Nat.mod_lt _ (by decide)⟩
  let q := squareMod j.val
  have hq : q.Prime := by dsimp [q,squareMod]; split <;> norm_num
  have : Fact q.Prime := ⟨hq⟩
  have cert : ∀ i : Fin 3, let m:=squareMod i.val
      firstP^3 ≡ 1 [MOD m] ∧ m-1=2*((m-1)/2) ∧
      let z := binPow (firstP:ZMod m) i.val + 2
      z≠0 ∧ binPow z ((m-1)/2)≠1 := by decide +kernel
  obtain ⟨per,size,nz,non⟩ := cert j
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ClassPell.reduce_exponent per a)
  change ((firstP^a:ℕ):ZMod q)=((firstP^j.val:ℕ):ZMod q) at eq
  push_cast at eq
  have g : (firstP:ZMod q)^a+2=(x:ZMod q)^2 := by
    exact_mod_cast congrArg (fun z : ℕ => (z:ZMod q)) gap
  rw [eq] at g
  rw [binPow_eq] at nz
  rw [binPow_eq,binPow_eq] at non
  have xn : (x:ZMod q)≠0 := by
    intro h
    rw [g,h] at nz
    simp at nz
  apply non
  rw [g,←pow_mul,←size]
  exact ZMod.pow_card_sub_one_eq_one xn

theorem first_all_exponents {r a b : ℕ} (hr : r.Prime) (ha : 2≤a) (hb : 2≤b)
    (index : Odd b → ∃ j : ℕ, 0<j ∧ j≤180 ∧ 2*b∣classOrder*j) : firstP^a+2≠r^b := by
  rcases Nat.even_or_odd b with ⟨k,hk⟩|od
  · have exp : b=k*2 := by omega
    rw [exp,pow_mul]
    exact first_no_square a (r^k)
  · exact first_excluded hr ha hb od (index od)

end A113609.Mirror
