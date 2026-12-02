import AdaptivePell
import FiveModuli

/-! # A cover of the units modulo 60 independent of the previous five auxiliary primes -/

namespace A113609.OddUpper
open MinusOne

set_option maxRecDepth 8192

def coverMod : ℕ := 11*31*41*61*1321*151*331
def coverSeed : ℕ := 5917965076835

private def forced (j : ℕ) : ℕ :=
  if j%5=1 then 11 else if j%10=7 then 31 else if j%20=13 then 41
  else if j%60=23 then 61 else if j%60=43 then 1321 else if j%30=19 then 151 else 331

private theorem forced_prime (j : ℕ) : (forced j).Prime := by
  unfold forced
  repeat' split
  all_goals norm_num

private theorem rows : ∀ j : Fin 60, j.val%2=1 → j.val%3≠0 → j.val%5≠0 →
    forced j.val ∣ coverMod ∧ (coverSeed^j.val+2)%forced j.val=0 ∧ forced j.val%17≠1 := by
  decide +kernel

theorem independent_cover : fiveMod.Coprime coverMod ∧ coverSeed.Coprime coverMod ∧
    coverMod=56308742593741 := by decide +kernel

theorem large_of_old {p : ℕ} (hm : p ≡ oldMod-1 [MOD oldMod]) : 25<p := by
  have x : p%oldMod=oldMod-1 := Eq.trans hm (by decide : (oldMod-1)%oldMod=oldMod-1)
  exact lt_of_lt_of_le (by decide : 25<oldMod-1) (x ▸ Nat.mod_le p oldMod)

private theorem upper_one {p r a b m : ℕ} (hw : p ≡ oldMod-1 [MOD oldMod])
    (hm : m∣oldMod) (ha : Odd a) (gap : p^a+2=r^b) : r^b ≡ 1 [MOD m] := by
  have red := ClassPell.reduce_exponent (x:=oldMod-1) (d:=2) (m:=oldMod) (by decide) a
  obtain ⟨i,hi⟩ := ha
  rw [show a%2=1 by omega, pow_one] at red
  rw [←gap]
  exact ((((hw.pow a).trans red).add_right 2).trans (by decide : oldMod-1+2 ≡ 1 [MOD oldMod])).of_dvd hm

/-- Eliminate the upper exponent in a finite unit group when it is coprime to the group order. -/
private theorem root_one {r b n : ℕ} (hb : 0<b) (h : r^b ≡ 1 [MOD n])
    (co : b.Coprime n.totient) : r ≡ 1 [MOD n] := by
  have hcop : (r^b).Coprime n := h.gcd_eq.trans (by simp)
  have eu := Nat.ModEq.pow_totient (hcop.coprime_dvd_left (dvd_pow_self r hb.ne'))
  have z₁ : (r : ZMod n)^b=1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have z₂ : (r : ZMod n)^n.totient=1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr eu
  have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one z₁) (orderOf_dvd_of_pow_eq_one z₂)
  rw [co.gcd_eq_one] at div
  have hz := orderOf_eq_one_iff.mp (Nat.dvd_one.mp div)
  exact (ZMod.natCast_eq_natCast_iff r 1 n).mp (by simpa using hz)

def fermatPart : ℕ := 8*(2^32-1)

theorem fermat_totient : fermatPart.totient=2^33 := by
  rw [show fermatPart = ((2 : ℕ)^3)*3*5*17*257*65537 by decide]
  rw [Nat.totient_mul (by decide : (((2 : ℕ)^3)*3*5*17*257).Coprime 65537)]
  rw [Nat.totient_mul (by decide : (((2 : ℕ)^3)*3*5*17).Coprime 257)]
  rw [Nat.totient_mul (by decide : (((2 : ℕ)^3)*3*5).Coprime 17)]
  rw [Nat.totient_mul (by decide : (((2 : ℕ)^3)*3).Coprime 5)]
  rw [Nat.totient_mul (by decide : (((2 : ℕ)^3)).Coprime 3)]
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0<3), Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 257), Nat.totient_prime (by norm_num : Nat.Prime 65537)]
  decide

theorem old_totient : oldMod.totient=2^47*3*5*17449 := by
  rw [show oldMod=fermatPart*641*6700417 by decide,
    Nat.totient_mul (by decide : (fermatPart*641).Coprime 6700417),
    Nat.totient_mul (by decide : fermatPart.Coprime 641), fermat_totient,
    Nat.totient_prime (by norm_num : Nat.Prime 641), Nat.totient_prime (by norm_num : Nat.Prime 6700417)]
  decide

theorem upper_base_residue {p r a b : ℕ} (hw : p ≡ oldMod-1 [MOD oldMod])
    (ha : Odd a) (hb : Odd b) (gap : p^a+2=r^b) : r ≡ 1 [MOD fermatPart] := by
  apply root_one hb.pos (upper_one hw (by decide : fermatPart∣oldMod) ha gap)
  rw [fermat_totient]
  exact (Nat.coprime_two_right.mpr hb).pow_right 33

theorem upper_base_or_exponent {p r a b : ℕ} (hw : p ≡ oldMod-1 [MOD oldMod])
    (ha : Odd a) (hb : Odd b) (gap : p^a+2=r^b) :
    r ≡ 1 [MOD oldMod] ∨ 3∣b ∨ 5∣b ∨ 17449∣b := by
  by_cases h3 : 3∣b
  · exact Or.inr (Or.inl h3)
  by_cases h5 : 5∣b
  · exact Or.inr (Or.inr (Or.inl h5))
  by_cases h17 : 17449∣b
  · exact Or.inr (Or.inr (Or.inr h17))
  apply Or.inl (root_one hb.pos (upper_one hw (dvd_refl _) ha gap) ?_)
  rw [old_totient]
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨(Nat.coprime_two_right.mpr hb).pow_right 47,
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm⟩,
    ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm⟩,
    ((by norm_num : Nat.Prime 17449).coprime_iff_not_dvd.mpr h17).symm⟩

/-- A unit exponent modulo 60 forces one of the seven primes to divide the value. -/
theorem cover_factor {a : ℕ} (oa : Odd a) (h3 : ¬3∣a) (h5 : ¬5∣a) :
    ∃ q : ℕ, q.Prime ∧ q≤1321 ∧ q∣coverMod ∧ q%17≠1 ∧ q∣coverSeed^a+2 := by
  let j : Fin 60 := ⟨a%60,Nat.mod_lt _ (by decide)⟩
  have hj2 : j.val%2=1 := by obtain ⟨k,hk⟩ := oa; change (a%60)%2=1; omega
  have hj3 : j.val%3≠0 := by change (a%60)%3≠0; omega
  have hj5 : j.val%5≠0 := by change (a%60)%5≠0; omega
  obtain ⟨dq,hq,neq⟩ := rows j hj2 hj3 hj5
  have per : coverSeed^60 ≡ 1 [MOD coverMod] := by decide +kernel
  have hpa := ClassPell.reduce_exponent per a
  have dgap := Nat.modEq_zero_iff_dvd.mp (((hpa.of_dvd dq).add_right 2).trans
    (show coverSeed^j.val+2 ≡ 0 [MOD forced j.val] from hq))
  have small : forced j.val≤1321 := by
    unfold forced
    repeat' split
    all_goals decide
  exact ⟨_,forced_prime _,small,dq,neq,dgap⟩

theorem three_or_five {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hw : p ≡ oldMod-1 [MOD oldMod]) (hc : p ≡ coverSeed [MOD coverMod])
    (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (gap : p^a+2=r^b) : 3∣a ∨ 5∣a := by
  have oa := ClassPell.large_gap_odd_lower hp hr (large_of_old hw) ha hb gap
  have r17 := upper_mod17 ob (upper_one hw (by decide : 17∣oldMod) oa gap)
  by_contra! h
  obtain ⟨q,hq,_,dq,neq,div⟩ := cover_factor oa h.1 h.2
  have dgap := (((hc.pow a).add_right 2).dvd_iff dq).mpr div
  have eq := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (gap ▸ dgap))
  exact neq (eq ▸ r17)

/-- The exponent half of Theorem 2.3 of Bérczes, Evertse and Győry,
specialized to T³+2 and T⁵+2. -/
def exponentLimit (d : ℕ) : ℕ := (10*d^2)^(40*d)*2^(11*d)
def PaperExponentBounds : Prop := ∀ d X Y b : ℕ, (d=3 ∨ d=5) → 1<Y → 3≤b →
    X^d+2=Y^b → b≤exponentLimit d

theorem bounded_upper (paper : PaperExponentBounds) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hw : p ≡ oldMod-1 [MOD oldMod]) (hc : p ≡ coverSeed [MOD coverMod])
    (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (gap : p^a+2=r^b) : b≤exponentLimit 5 := by
  have hb3 : 3≤b := by obtain ⟨i,hi⟩ := ob; omega
  rcases three_or_five hp hr hw hc ha hb ob gap with ⟨k,hk⟩ | ⟨k,hk⟩
  · have h := paper 3 (p^k) r b (Or.inl rfl) hr.one_lt hb3
      (by simpa [hk,pow_mul,Nat.mul_comm 3 k] using gap)
    exact h.trans (by decide +kernel : exponentLimit 3 ≤ exponentLimit 5)
  · exact paper 5 (p^k) r b (Or.inr rfl) hr.one_lt hb3
      (by simpa [hk,pow_mul,Nat.mul_comm 5 k] using gap)

/-- The height half of Theorem 2.1 over the rationals. -/
def heightLimit (d b : ℕ) : ℕ := (6*d)^(14*b^3*d^3)*2^(8*b^2*d^3)
def PaperHeightBounds : Prop := ∀ d X Y b : ℕ, (d=3 ∨ d=5) → 1<Y → 3≤b →
    X^d+2=Y^b → Real.log X≤(heightLimit d b : ℝ)

private theorem height_mono {d D b E : ℕ} (hd : d≤D) (hdpos : 0<d) (hb : b≤E) :
    (heightLimit d b : ℝ) ≤ (heightLimit D E : ℝ) := by
  exact_mod_cast (show heightLimit d b ≤ heightLimit D E by unfold heightLimit; gcongr <;> omega)

/-- The seven small moduli alone suffice above a uniform height.
The later complete subprogressions use only the exponent estimate. -/
theorem seven_log_bound (ex : PaperExponentBounds) (he : PaperHeightBounds)
    {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hw : p ≡ oldMod-1 [MOD oldMod])
    (hc : p ≡ coverSeed [MOD coverMod]) (ha : 2≤a) (hb : 2≤b) (ob : Odd b)
    (gap : p^a+2=r^b) : Real.log p ≤ (heightLimit 5 (exponentLimit 5) : ℝ) := by
  have hE := bounded_upper ex hp hr hw hc ha hb ob gap
  have hb3 : 3≤b := by obtain ⟨i,hi⟩ := ob; omega
  have base (d k : ℕ) (hd : d=3 ∨ d=5) (hk : a=d*k) :
      Real.log p ≤ (heightLimit 5 (exponentLimit 5) : ℝ) := by
    have hkpos : 0<k := by
      by_contra! z
      have hk0 : k=0 := by omega
      rw [hk0,Nat.mul_zero] at hk
      omega
    have bound := he d (p^k) r b hd hr.one_lt hb3
      (by simpa [hk,pow_mul,Nat.mul_comm d k] using gap)
    have monotone := height_mono (show d≤5 by omega) (show 0<d by omega) hE
    have lower := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast hp.pos)
      (show (p:ℝ)≤((p^k:ℕ):ℝ) by exact_mod_cast Nat.le_pow (a:=p) hkpos)
    exact lower.trans (bound.trans monotone)
  rcases three_or_five hp hr hw hc ha hb ob gap with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact base 3 k (Or.inl rfl) hk
  · exact base 5 k (Or.inr rfl) hk

end A113609.OddUpper
