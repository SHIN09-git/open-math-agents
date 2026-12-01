import CoreClassification
import DecimalMatching
import DecimalCertificate
import Mathlib.NumberTheory.LucasPrimality

/-! The single unresolved exponent at 2 * 10^411.
All numerical comparisons use kernel reduction on bounded integers. -/
namespace A113010Gap.Two411
open CoreBounds
set_option maxRecDepth 10000
set_option exponentiation.threshold 5000

def s : ℕ := exponentAt 2 411
def coreLength : ℕ := 2*10^411-411*s
def edge : ℕ := 10^406
def w : ℕ := 50*edge
def bits : ℕ := s/3
def middle : ℕ := coreLength - (2*w + 2*edge)
def cutAt : ℕ := middle + 2*w + edge

private theorem fixed_at {u k e : ℕ} (he : e=exponentAt u k)
    (hl : 2≤u) (hu : u≤9) (hk : 0<k) (hk' : k≤2000) (hm : k∈keptShifts u) :
    (∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^k*u) ↔
      digitSum (u^e)=e := by
  subst e
  exact retained_fixed_iff hl hu hk hk' hm

theorem fixed_iff :
    (∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^411*2) ↔
      digitSum (2^s) = s :=
  fixed_at (u:=2) (k:=411) (e:=s) rfl (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exponent_checks : 10^408 ≤ s ∧ s < 10^409 ∧ Nat.Coprime s (2*10^411) ∧ s%18=5 := by
  decide +kernel

private theorem unshift_length {u k e : ℕ} (hu : 0<u)
    (hw : Width ((10^k*u)^e) (10^k*u)) :
    (Nat.digits 10 (u^e)).length = u*10^k-k*e := by
  let d := 10^k*u
  have hp : 0 < d^e := Nat.pow_pos (by dsimp [d]; positivity)
  have ha : Width (d^e) (Nat.digits 10 (d^e)).length :=
    ⟨Nat.base_pow_length_digits_le 10 _ (by decide) hp.ne',Nat.lt_base_pow_length_digits (by decide)⟩
  have he := le_antisymm (width_mono ha hw le_rfl) (width_mono hw ha le_rfl)
  have hd := (lift_digit_data u e k hu).2
  change (Nat.digits 10 (d^e)).length = _ at hd
  rw [he] at hd
  rw [mul_comm (10^k)] at hd
  omega

private theorem candidate_pass : Pass (10^411*2) s :=
  (core_table s (u:=2) (k:=411) (by decide) (by decide)
    (by decide) (by decide)).mpr ⟨by decide,rfl⟩

theorem length_exact : (Nat.digits 10 (2^s)).length = coreLength :=
  unshift_length (u:=2) (k:=411) (e:=s) (by decide) candidate_pass.1

theorem width_budget : coreLength = edge + cutAt ∧ 0 < edge ∧ 0 < w ∧
    18*edge + 9*w ≤ s-9 ∧ s+9 ≤ 9*w+9*middle ∧ bits+1358 ≤ 33*(5*edge) := by
  decide +kernel

private theorem modulus_bound {a r t W : ℕ} (hW : W=50*t) (hr : r ≤ 2^1358) (ha : a+1358 ≤ 33*(5*t)) :
    2^a*r ≤ 10^W := by
  subst W
  calc
    2^a*r ≤ 2^a*2^1358 := Nat.mul_le_mul_left _ hr
    _ = 2^(a+1358) := (pow_add _ _ _).symm
    _ ≤ 2^(33*(5*t)) := Nat.pow_le_pow_right (by decide) ha
    _ = (2^33)^(5*t) := pow_mul _ _ _
    _ ≤ (10^10)^(5*t) := Nat.pow_le_pow_left (by decide) _
    _ = 10^(50*t) := by rw [← pow_mul, show 10*(5*t)=50*t by omega]

private theorem modulus_fits : 2^bits*s ≤ 10^w :=
  modulus_bound (a:=bits) (r:=s) (t:=edge) (W:=w) rfl (by decide +kernel) width_budget.2.2.2.2.2

private theorem odd_complement {k : ℕ} (hk : 0 < k) : Odd (10^k-1 : ℕ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨5*10^j-1, ?_⟩
  have h : 0 < (10:ℕ)^j := by positivity
  rw [pow_succ]; omega

private theorem coprime_from_powmod {a m e depth : ℕ} (ha : 0<a) (he : e<2^depth)
    (hc : 0<Certificate.powerMod a m depth e ∧ (Certificate.powerMod a m depth e-1).Coprime m) :
    (a^e-1).Coprime m := by
  let r := Certificate.powerMod a m depth e
  have hr : r=a^e%m := Certificate.powerMod_eq _ _ _ _ he
  have hu : a^e ≡ r [MOD m] := by rw [hr]; exact (Nat.mod_modEq _ _).symm
  have hd := hu.sub_right (a:=1) (Nat.pow_pos (n:=e) ha) hc.1
  change Nat.gcd (a^e-1) m = 1
  rw [hd.gcd_eq]
  exact hc.2

private theorem exponent_coprime : (10^w-1).Coprime s :=
  coprime_from_powmod (a:=10) (m:=s) (e:=w) (depth:=1355)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem joint_coprime {k b e : ℕ} (hk : 0<k) (hc : (10^k-1).Coprime e) :
    (10^k-1).Coprime (2^b*e) :=
  ((odd_complement hk).coprime_two_right.pow_right b).mul_right hc

private theorem same_length {x n e h : ℕ} (he : 0<e)
    (hn : (Nat.digits 10 n).length=e+h) (hh : x/10^h=n/10^h) :
    (Nat.digits 10 x).length = e+h := by
  have hp : 0 < (10:ℕ)^h := by positivity
  have cuts (j : ℕ) : x < 10^(j+h) ↔ n < 10^(j+h) := by
    rw [pow_add, ← Nat.div_lt_iff_lt_mul hp, ← Nat.div_lt_iff_lt_mul hp, hh]
  apply le_antisymm
  · apply (Nat.digits_length_le_iff (by decide) x).2
    exact (cuts e).2 ((Nat.digits_length_le_iff (by decide) n).1 hn.le)
  · have hn' : ¬ n < 10^(e-1+h) := by
      intro hbad
      have hlen := (Nat.digits_length_le_iff (by decide : 1<10) n).2 hbad
      omega
    have hx := (Nat.lt_digits_length_iff (by decide : 1<10) x).2 (not_lt.mp (fun hbad => hn' ((cuts (e-1)).1 hbad)))
    omega

private theorem length_and_sum {n v L e f W q h : ℕ} (hn : (Nat.digits 10 n).length=L)
    (hcut : h=f+2*W+e) (hlen : L=e+h) (he : 0<e)
    (hlo : 18*e+9*W≤v) (hhi : v≤9*W+9*f)
    (hq : 0<q) (hsize : q≤10^W) (cop : (10^W-1).Coprime q) :
    ∃ y, (Nat.digits 10 y).length = L ∧
      y/10^h=n/10^h ∧ y%10^e=n%10^e ∧
      y ≡ n [MOD q * 10^e] ∧ digitSum y=v := by
  subst h
  have hn' := hn.trans hlen
  have hncap := (Nat.digits_length_le_iff (by decide : 1<10) n).1 hn'.le
  have hp : n / 10^(f+2*W+e) < 10^e := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [pow_add] at hncap)
  have headCap := suffix_capacity (n/10^(f+2*W+e)) e
  rw [Nat.mod_eq_of_lt hp] at headCap
  have tailCap := suffix_capacity n e
  have ha : digitSum (n/10^(f+2*W+e)) + digitSum (n%10^e) + 9*W ≤ v := by omega
  have hz : v ≤ digitSum (n/10^(f+2*W+e)) + digitSum (n%10^e) + 9*W + 9*f := by omega
  obtain ⟨y,hp',hr,hm,hs⟩ := DecimalMatching.match_ends
    (N:=n) (v:=v) (f:=f) (w:=W) (t:=e) (q:=q) hq hsize cop ha hz
  exact ⟨y,(same_length he hn' hp').trans hlen.symm,hp',hr,hm,hs⟩

private theorem positive_product {b r : ℕ} (hr : 0<r) : 0 < 2^b*r :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hr

private theorem modulus_pos : 0 < 2^bits*s :=
  positive_product (b:=bits) (r:=s) (by decide +kernel)

private theorem modulus_coprime : (10^w-1).Coprime (2^bits*s) :=
  joint_coprime (k:=w) (b:=bits) (e:=s) width_budget.2.2.1 exponent_coprime

/-- Decimal ends and a congruence admit every digit sum from s-9 to s+9. -/
theorem completions {n v : ℕ} (hn : (Nat.digits 10 n).length=coreLength)
    (hl : s-9 ≤ v) (hu : v ≤ s+9) :
    ∃ y, (Nat.digits 10 y).length = coreLength ∧
      y/10^cutAt=n/10^cutAt ∧ y%10^edge=n%10^edge ∧
      y ≡ n [MOD 2^bits*s * 10^edge] ∧ digitSum y=v :=
  length_and_sum (n:=n) (v:=v) (L:=coreLength) (e:=edge) (W:=w) (h:=cutAt) (f:=middle) (q:=2^bits*s)
    hn rfl width_budget.1 width_budget.2.1 (width_budget.2.2.2.1.trans hl)
    (hu.trans width_budget.2.2.2.2.1) modulus_pos modulus_fits modulus_coprime

private theorem power_divides {a b : ℕ} (h : b≤a) : 2^b ∣ (2:ℕ)^a := pow_dvd_pow _ h

private theorem keep_residues {n a v b e L h : ℕ}
    (ex : ∃ y, (Nat.digits 10 y).length=L ∧ y/10^h=n/10^h ∧ y%10^e=n%10^e ∧
      y ≡ n [MOD 2^b*a * 10^e] ∧ digitSum y=v)
    (hdvd : 2^b ∣ n) (hn : n ≡ a [MOD 9]) (hv : v ≡ a [MOD 9]) :
    ∃ y, (Nat.digits 10 y).length=L ∧ y/10^h=n/10^h ∧ y%10^e=n%10^e ∧
      2^b ∣ y ∧ y ≡ n [MOD a] ∧ y ≡ n [MOD 9] ∧ digitSum y=v := by
  obtain ⟨y,hlen,hp,ht,hm,hs⟩ := ex
  have hprod := hm.of_dvd (dvd_mul_right (2^b*a) (10^e))
  have h2 := hprod.of_dvd (dvd_mul_right (2^b) a)
  have hdigit : y ≡ digitSum y [MOD 9] := Nat.modEq_nine_digits_sum y
  rw [hs] at hdigit
  exact ⟨y,hlen,hp,ht,Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)),
         hprod.of_dvd (dvd_mul_left a (2^b)), (hdigit.trans hv).trans hn.symm, hs⟩

private theorem reduce_base {u d e : ℕ} (hb : u ≡ d [MOD 9]) (hp : Pass d e) :
    u^e ≡ e [MOD 9] := (hb.pow e).trans hp.2

theorem mod_nine : (2:ℕ)^s ≡ s [MOD 9] :=
  reduce_base (u:=2) (d:=10^411*2) (e:=s) (by decide +kernel) candidate_pass

private theorem divides_from_length {n e L : ℕ} (hlen : (Nat.digits 10 n).length=L)
    (hbound : 9*L < 3*e) (he : e%9=5) (hn : n ≡ e [MOD 9]) :
    e ∣ digitSum n ↔ digitSum n=e := by
  have hcap := suffix_capacity n L
  have hlt := Nat.lt_base_pow_length_digits (m:=n) (by decide : 1<10)
  rw [hlen] at hlt
  rw [Nat.mod_eq_of_lt hlt] at hcap
  have hres : digitSum n % 9=e%9 := (Nat.modEq_nine_digits_sum n).symm.trans hn
  constructor
  · rintro ⟨k,hk⟩
    have hk3 : k<3 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left e h
      omega
    rw [hk,Nat.mul_mod,he] at hres
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
    · norm_num at hres
    · simpa using hk
    · norm_num at hres
  · rintro h
    rw [h]

/-- For the pinned exponent, divisibility of the actual digit sum by s
already forces equality. -/
theorem divides_iff_equal : s ∣ digitSum (2^s) ↔ digitSum (2^s)=s :=
  divides_from_length (n:=2^s) (e:=s) (L:=coreLength) length_exact
    (by decide +kernel) (by decide +kernel) mod_nine

def factor : ℕ := 30970851100151

private theorem zmod_test {a e p depth : ℕ} (he : e<2^depth) :
    ((a : ZMod p)^e=1) ↔ Certificate.powerMod a p depth e=1%p := by
  rw [Certificate.powerMod_eq _ _ _ _ he]
  simpa only [Nat.cast_pow,Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a^e) 1 p

set_option maxRecDepth 80000 in
theorem factor_prime : factor.Prime := by
  apply lucas_primality factor (7 : ZMod factor)
  · exact (zmod_test (a:=7) (p:=factor) (depth:=45) (e:=factor-1)
      (by decide +kernel)).2 (by decide +kernel)
  · intro q hq hd
    have hf : factor-1=2*5*5*13*3137*15188863 := by decide +kernel
    rw [hf] at hd
    simp only [hq.dvd_mul] at hd
    have h2 := Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)
    have h5 := Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)
    have h13 := Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)
    have h3137 := Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 3137)
    have h151 := Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 15188863)
    simp only [h2,h5,h13,h3137,h151] at hd
    have hcases : q=2 ∨ q=5 ∨ q=13 ∨ q=3137 ∨ q=15188863 := by tauto
    rcases hcases with rfl|rfl|rfl|rfl|rfl
    all_goals
      apply (zmod_test (a:=7) (p:=factor) (depth:=45) (by decide +kernel)).not.mpr
      decide +kernel

theorem factor_data : factor ∣ s ∧ s % (9*factor) = factor := by decide +kernel

theorem power_mod_factor : 2^s % factor = 2113833737708 := by
  rw [← Certificate.powerMod_eq 2 factor 1358 s (by decide +kernel)]
  decide +kernel

theorem factor_test (h : digitSum (2^s)=s) : digitSum (2^s) % (9*factor) = factor := by
  rw [h]; exact factor_data.2

/-- True length and common residues, including mod s, mod nine and 2^(s/3), with
three distinct digit sums. All witnesses here are ordinary decimal integers. -/
theorem compatible_sums {v : ℕ} (hv : v=s-9 ∨ v=s ∨ v=s+9) :
    ∃ y, (Nat.digits 10 y).length=coreLength ∧
      y/10^cutAt=2^s/10^cutAt ∧ y%10^edge=2^s%10^edge ∧
      2^bits ∣ y ∧ y ≡ 2^s [MOD s] ∧ y ≡ 2^s [MOD 9] ∧ digitSum y=v := by
  have hs9 : 9 ≤ s := (by decide +kernel)
  have hr : v ≡ s [MOD 9] := by
    change v%9=s%9
    rcases hv with h|h|h <;> omega
  have hx := completions (n:=2^s) (v:=v) length_exact (by rcases hv with h|h|h <;> omega)
    (by rcases hv with h|h|h <;> omega)
  have hdvd : 2^bits ∣ (2:ℕ)^s := power_divides (a:=s) (b:=bits) (Nat.div_le_self s 3)
  exact keep_residues (n:=2^s) (a:=s) (v:=v) (b:=bits) (e:=edge) (L:=coreLength) (h:=cutAt)
    hx hdvd mod_nine hr

/-- Divide-and-conquer sum for a padded block of 2^h decimal positions. -/
private def blockSum : ℕ → ℕ → ℕ
  | 0,n => n
  | h+1,n => blockSum h (n % 10^(2^h)) + blockSum h (n / 10^(2^h))

private theorem blockSum_correct {n h : ℕ} (hn : n < 10^(2^h)) :
    blockSum h n = digitSum n := by
  induction h generalizing n with
  | zero =>
    have h1 : n < 10 := by simpa using hn
    interval_cases n <;> decide
  | succ h ih =>
    have hp : 0 < (10:ℕ)^(2^h) := by positivity
    have ht : n < (10^(2^h))*(10^(2^h)) := by
      simpa only [pow_succ 2 h, Nat.mul_two, pow_add] using hn
    rw [blockSum, ih (Nat.mod_lt _ hp), ih ((Nat.div_lt_iff_lt_mul hp).2 ht)]
    exact digitSum_split n (2^h)

theorem suffix4096 : digitSum (2^s % 10^4096)=18530 := by
  let r := Certificate.powerMod 2 (10^4096) 1358 s
  have hr : r=2^s % 10^4096 := Certificate.powerMod_eq _ _ _ _ (by decide +kernel)
  have hi : r < 10^(2^12) := by
    rw [hr]
    exact Nat.mod_lt _ (by positivity)
  have hv : blockSum 12 r=18530 := by decide +kernel
  rw [← hr]
  exact (blockSum_correct (h:=12) hi).symm.trans hv

theorem suffix_min_width {k : ℕ} (hs : s < digitSum (2^s % 10^k)) : s/9+1 ≤ k := by
  have := suffix_capacity (2^s) k
  omega

theorem threshold_scale :
    5402*10^404 < s/9+1 ∧ s/9+1 < 5403*10^404 ∧
    36910*coreLength < 100000*(s/9+1) ∧ 100000*(s/9+1) < 36911*coreLength := by
  decide +kernel

end A113010Gap.Two411
