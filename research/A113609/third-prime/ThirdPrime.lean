import PellCandidates

/-! # A third prime in denominators of Pell solutions for A113609 -/

namespace A113609.ThirdPrime

/-- A prime factor of the denominator outside the two bases. -/
def HasThird (p r y : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q ∣ y ∧ q ≠ p ∧ q ≠ r

/-- For odd D the hypotheses on the denominator say exactly that y is an odd multiple of D. -/
theorem odd_multiple_iff {D y : ℕ} (hD : Odd D) :
    (∃ k : ℕ, Odd k ∧ y=D*k) ↔ Odd y ∧ D ∣ y := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨hD.mul hk, dvd_mul_right _ _⟩
  · rintro ⟨hy, k, rfl⟩
    exact ⟨k, (Nat.odd_mul.mp hy).2, rfl⟩

/-- This holds for every nonnegative integer solution, independently of minimality. -/
theorem three_dvd_y {D x y : ℕ} (hD : D % 3 = 1)
    (hn : x^2 = 1 + D*y^2) : 3 ∣ y := by
  have hd : (D : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' D 1 3).2 hD
  have h := congrArg (fun k : ℕ => (k : ZMod 3)) hn
  push_cast at h
  rw [hd, one_mul] at h
  have tab : ∀ u v : ZMod 3, u^2 = 1+v^2 → v=0 := by decide
  exact (ZMod.natCast_eq_zero_iff y 3).1 (tab _ _ h)

theorem third_of_product_mod_three {p r x y : ℕ} (hD : (p*r)%3=1)
    (hn : x^2=1+p*r*y^2) : HasThird p r y := by
  refine ⟨3, Nat.prime_three, three_dvd_y hD hn, ?_, ?_⟩
  · rintro rfl
    simp at hD
  · rintro rfl
    simp at hD

private theorem bases_of_product {p r a b m n y : ℕ}
    (hp : p.Prime) (hr : r.Prime) (ha : a.Prime) (hb : b.Prime) (hne : p ≠ r)
    (h : a^m*b^n = p*r*y^2) : (a=p ∧ b=r) ∨ (a=r ∧ b=p) := by
  have side {q : ℕ} (hq : q.Prime) (hd : q ∣ a^m*b^n) : q=a ∨ q=b :=
    (hq.dvd_mul.mp hd).imp (fun t => (Nat.prime_dvd_prime_iff_eq hq ha).1 (hq.dvd_of_dvd_pow t))
      (fun t => (Nat.prime_dvd_prime_iff_eq hq hb).1 (hq.dvd_of_dvd_pow t))
  have hpa := side hp (h ▸ dvd_mul_of_dvd_left (dvd_mul_right p r) (y^2))
  have hra := side hr (h ▸ dvd_mul_of_dvd_left (dvd_mul_left r p) (y^2))
  rcases hpa with hp'|hp' <;> rcases hra with hr'|hr' <;> grind

private theorem exponent_of_product {p r m n y : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hy : 0 < y) (h : p^m*r^n = p*r*y^2) :
    m = 2*y.factorization p + 1 := by
  have e := congrArg (fun z : ℕ => z.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.factorization_mul (mul_ne_zero hp.ne_zero hr.ne_zero) (pow_ne_zero _ hy.ne'),
    Nat.factorization_mul hp.ne_zero hr.ne_zero, hp.factorization_pow, hr.factorization_pow,
    Nat.factorization_pow, hp.factorization, hr.factorization, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Finsupp.smul_apply,
    nsmul_eq_mul] at e
  omega

/-- In the absence of a third prime the two neighbors are prime powers with
specified odd exponents, in one of the two possible orders. -/
theorem gap_of_no_third {p r x y : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hx : 2 < x) (he : Even x) (hy : 0 < y) (hn : x^2 = 1+p*r*y^2)
    (hd : p*r ∣ y) (hthird : ¬ HasThird p r y) :
    ∃ i j : ℕ, p^(2*i+3)+2=r^(2*j+3) ∨ r^(2*j+3)+2=p^(2*i+3) := by
  have hs : y.primeFactors ⊆ {p,r} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    exact hthird ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, h⟩
  obtain ⟨h₁,h₂⟩ := (Followup.neighbors_iff_y_support hp hr hne hx he hy hn).2 hs
  obtain ⟨a,m,ha,_,ham⟩ := (isPrimePow_nat_iff _).1 h₁
  obtain ⟨b,n,hb,_,hbn⟩ := (isPrimePow_nat_iff _).1 h₂
  have h : a^m*b^n = p*r*y^2 := by
    rw [ham, hbn]
    have hxm : x-1+1=x := by omega
    nlinarith [congrArg (·^2) hxm]
  have hadd : a^m+2=b^n := by omega
  have powers {v w k l : ℕ} (hv : v.Prime) (hw : w.Prime) (hvw : v≠w)
      (hdv : v ∣ y) (hdw : w ∣ y) (ef : v^k*w^l=v*w*y^2) :
      k = 2*(y.factorization v-1)+3 ∧ l = 2*(y.factorization w-1)+3 := by
    have ek := exponent_of_product hv hw hvw hy ef
    have ef' : w^l*v^k = w*v*y^2 := by rwa [mul_comm (w^l), mul_comm w v]
    have el := exponent_of_product hw hv hvw.symm hy ef'
    have := hv.factorization_pos_of_dvd hy.ne' hdv
    have := hw.factorization_pos_of_dvd hy.ne' hdw
    omega
  have dp := (dvd_mul_right p r).trans hd
  have dr := (dvd_mul_left r p).trans hd
  refine ⟨y.factorization p-1, y.factorization r-1, ?_⟩
  rcases bases_of_product hp hr ha hb hne h with ⟨ea,eb⟩|⟨ea,eb⟩ <;> subst a <;> subst b
  · obtain ⟨em,en⟩ := powers hp hr hne dp dr h
    exact Or.inl (em ▸ en ▸ hadd)
  · obtain ⟨em,en⟩ := powers hr hp hne.symm dr dp (by rwa [mul_comm r p])
    exact Or.inr (em ▸ en ▸ hadd)

private theorem coordinates {p r x y : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hr2 : 2 < r) (hy : Odd y) (hn : x^2 = 1+p*r*y^2) :
    2 < x ∧ Even x ∧ 0 < y := by
  have hypos : 0 < y := by obtain ⟨k,hk⟩ := hy; omega
  have hpos : 0 < y^2 := by positivity
  have hD := Nat.mul_le_mul (Nat.mul_le_mul hp2 hr2) (show 1 ≤ y^2 from hpos)
  have hlarge : 2 < x := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    omega
  have ho := ((hp.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega))).mul (hy.pow (n:=2))
  have he : Even (x^2) := hn ▸ (show Odd (1 : ℕ) by decide).add_odd ho
  exact ⟨hlarge, (Nat.even_pow.1 he).1, hypos⟩

/-- Any divisor of the cube of one base gives a signed power congruence for the other. -/
private theorem signed_power {p r i j M : ℕ} (hM : M ∣ p^3)
    (hg : p^(2*i+3)+2=r^(2*j+3) ∨ r^(2*j+3)+2=p^(2*i+3)) :
    (r : ZMod M)^(2*j+3) = 2 ∨ (r : ZMod M)^(2*j+3) = -2 := by
  have hzero : (p : ZMod M)^3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hM
  have hp0 : (p : ZMod M)^(2*i+3) = 0 := by rw [pow_add, hzero, mul_zero]
  rcases hg with h|h
  · left
    have hh := congrArg (fun z : ℕ => (z : ZMod M)) h
    push_cast at hh
    simpa only [hp0, zero_add] using hh.symm
  · right
    have hh := congrArg (fun z : ℕ => (z : ZMod M)) h
    push_cast at hh
    rw [hp0] at hh
    exact eq_neg_of_add_eq_zero_left hh

/-- A computable exclusion for any two odd prime bases. Both signs are handled
by squaring: a power of r equal to ±2 modulo M forces 4^t=1 when r^t=1. -/
theorem third_of_power_test {p r x y M t : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hr2 : 2 < r) (hne : p ≠ r) (hy : Odd y) (hd : p*r ∣ y)
    (hn : x^2 = 1+p*r*y^2) (hM : M ∣ p^3)
    (hr1 : (r : ZMod M)^t=1) (h4 : (4 : ZMod M)^t≠1) : HasThird p r y := by
  by_contra hthird
  obtain ⟨hx,he,hypos⟩ := coordinates hp hr hp2 hr2 hy hn
  obtain ⟨i,j,hg⟩ := gap_of_no_third hp hr hne hx he hypos hn hd hthird
  have hs : ((r : ZMod M)^(2*j+3))^2=4 := by
    rcases signed_power hM hg with h|h <;> rw [h] <;> ring
  apply h4
  rw [← hs, pow_right_comm _ 2 t, pow_right_comm _ (2*j+3) t, hr1, one_pow, one_pow]

/-- Outside these eight residue classes the base pair (5,r), for any prime
r > 5, forces a third prime. -/
def fiveResidues : List ℕ := [103, 127, 223, 247, 367, 463, 487, 583]

private theorem oddPower_mod24 {a : ZMod 24} (h : a^2=1) (i : ℕ) :
    a^(2*i+3)=a := by
  rw [show 2*i+3=2*(i+1)+1 by omega, pow_succ, pow_mul, h, one_pow, one_mul]

private theorem not_dvd_larger_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlt : q < r) : ¬ q ∣ r := fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hr).1 h)

private theorem prime_square_mod24 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : ZMod 24)^2=1 := by
  have tab : ∀ z : ZMod 24, ¬ 2 ∣ z.val → ¬ 3 ∣ z.val → z^2=1 := by decide
  apply tab
  · rw [ZMod.val_natCast, Nat.dvd_mod_iff (by decide : 2 ∣ 24)]
    exact not_dvd_larger_prime Nat.prime_two hp (by omega)
  · rw [ZMod.val_natCast, Nat.dvd_mod_iff (by decide : 3 ∣ 24)]
    exact not_dvd_larger_prime Nat.prime_three hp hp3

private theorem oriented_mod24 {p r i j : ℕ} (hp : (p : ZMod 24)^2=1)
    (hr : (r : ZMod 24)^2=1) (h : p^(2*i+3)+2=r^(2*j+3)) : (p : ZMod 24)+2=r := by
  have hh := congrArg (fun z : ℕ => (z : ZMod 24)) h
  push_cast at hh
  rwa [oddPower_mod24 hp, oddPower_mod24 hr] at hh

/-- The two residues are recorded in increasing order, independent of which
of the two powers is smaller. -/
def pairs24 : List (ℕ × ℕ) := [(1,23), (5,7), (11,13), (17,19)]

theorem third_outside_mod24 {p r x y : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hr3 : 3 < r) (hne : p ≠ r) (hy : Odd y) (hd : p*r ∣ y)
    (hn : x^2=1+p*r*y^2)
    (hout : (min (p%24) (r%24), max (p%24) (r%24)) ∉ pairs24) : HasThird p r y := by
  by_contra hthird
  obtain ⟨hx,he,hypos⟩ := coordinates hp hr (by omega) (by omega) hy hn
  obtain ⟨i,j,hg⟩ := gap_of_no_third hp hr hne hx he hypos hn hd hthird
  have sp := prime_square_mod24 hp hp3
  have sr := prime_square_mod24 hr hr3
  have hm := hg.imp (oriented_mod24 sp sr) (oriented_mod24 sr sp)
  have tab : ∀ a b : ZMod 24, a^2=1 → b^2=1 → (a+2=b ∨ b+2=a) →
      (min a.val b.val, max a.val b.val) ∈ pairs24 := by decide
  apply hout
  simpa only [ZMod.val_natCast] using tab _ _ sp sr hm

set_option maxRecDepth 8192 in
private theorem five_gap_residue {r i j : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (hg : 5^(2*i+3)+2=r^(2*j+3) ∨ r^(2*j+3)+2=5^(2*i+3)) :
    r%600 ∈ fiveResidues := by
  have h3 := not_dvd_larger_prime Nat.prime_three hr (by omega)
  have h5 := not_dvd_larger_prime (by decide : Nat.Prime 5) hr hr5
  have sq := prime_square_mod24 hr (by omega)
  have sf : ((5 : ℕ) : ZMod 24)^2=1 := by decide
  have hr24 : (r : ZMod 24)=7 := by
    rcases hg with h|h
    · exact (oriented_mod24 sf sq h).symm
    · have hh := oriented_mod24 sq sf h
      have eq3 : (r : ZMod 24)=3 := by linear_combination hh
      have hrem := (ZMod.natCast_eq_natCast_iff' r 3 24).1 eq3
      exact (h3 ((Nat.dvd_mod_iff (by decide : 3 ∣ 24)).1 (hrem ▸ (by decide : 3 ∣ 3%24)))).elim
  have hpowers := signed_power (by decide : 25 ∣ 5^3) hg
  have nontrivial {t : ℕ} (ht : (2 : ZMod 25)^t≠1) (ht' : (-2 : ZMod 25)^t≠1) :
      (r : ZMod 25)^t ≠ 1 := by
    intro hrt
    have hbase : ((r : ZMod 25)^(2*j+3))^t=1 := by rw [pow_right_comm, hrt, one_pow]
    rcases hpowers with h|h
    · exact ht (h ▸ hbase)
    · exact ht' (h ▸ hbase)
  have h4 := nontrivial (t:=4) (by decide) (by decide)
  have h10 := nontrivial (t:=10) (by decide) (by decide)
  have tab : ∀ k : Fin 600, k.val%24=7 → ¬5 ∣ k.val →
      (k.val : ZMod 25)^4≠1 → (k.val : ZMod 25)^10≠1 → k.val ∈ fiveResidues := by decide
  let k : Fin 600 := ⟨r%600, Nat.mod_lt _ (by decide)⟩
  have hk25 : (k.val : ZMod 25)=(r : ZMod 25) := by
    change ((r%600 : ℕ) : ZMod 25)=r
    apply (ZMod.natCast_eq_natCast_iff' ..).2
    exact Nat.mod_mod_of_dvd _ (by decide)
  exact tab k (by simpa only [k, Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 600)] using
    (ZMod.natCast_eq_natCast_iff' r 7 24).1 hr24)
    (by simpa only [k, Nat.dvd_mod_iff (by decide : 5 ∣ 600)] using h5)
    (hk25 ▸ h4) (hk25 ▸ h10)

theorem third_for_five {r x y : ℕ} (hr : r.Prime) (hr5 : 5 < r) (hy : Odd y)
    (hd : 5*r ∣ y) (hn : x^2=1+5*r*y^2) (hout : r%600 ∉ fiveResidues) :
    HasThird 5 r y := by
  by_contra hthird
  have hp : Nat.Prime 5 := by decide
  obtain ⟨hx,he,hypos⟩ := coordinates hp hr (by decide) (by omega) hy hn
  obtain ⟨i,j,hg⟩ := gap_of_no_third hp hr hr5.ne hx he hypos hn hd hthird
  exact hout (five_gap_residue hr hr5 hg)


/-- A specialization where one of the original bases is 3. -/
theorem third_for_three {r x y : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hy : Odd y)
    (hd : 3*r ∣ y) (hn : x^2=1+3*r*y^2) (hclass : r%9=1 ∨ r%9=8) :
    HasThird 3 r y := by
  apply third_of_power_test Nat.prime_three hr (by decide) (by omega) hr3.ne hy hd hn
    (by decide : 9 ∣ 3^3) (t:=2) _ (by decide)
  rcases hclass with h|h
  · rw [show (r : ZMod 9)=1 from (ZMod.natCast_eq_natCast_iff' r 1 9).2 h]; decide
  · rw [show (r : ZMod 9)=8 from (ZMod.natCast_eq_natCast_iff' r 8 9).2 h]; decide

private theorem odd_prime_dvd {a : ℕ} (ha : 2<a) (h4 : ¬4 ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q ∣ a := by
  by_cases he : 2 ∣ a
  · obtain ⟨b,rfl⟩ := he
    have hodd : ¬2 ∣ b := fun h => h4 (Nat.mul_dvd_mul_left 2 h)
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
    exact ⟨q,hq,fun h => hodd (h ▸ hd), hd.trans (dvd_mul_left b 2)⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show a≠1 by omega)
    exact ⟨q,hq,fun h => he (h ▸ hd),hd⟩

/-- If one also allows an even base, the literal odd-multiple hypothesis
forces a third prime for every other odd prime r. Here y itself is even. -/
theorem third_for_two {r x y : ℕ} (hr : r.Prime) (hr2 : 2<r)
    (hm : ∃ k : ℕ, Odd k ∧ y=2*r*k) (hn : x^2=1+2*r*y^2) : HasThird 2 r y := by
  obtain ⟨k,hk,rfl⟩ := hm
  have hxo : Odd x := (Nat.odd_pow_iff (by decide : 2≠0)).1 (hn ▸
    (show Odd (1+2*r*(2*r*k)^2) from ⟨r*(2*r*k)^2, by ring⟩))
  obtain ⟨n,rfl⟩ := hxo
  have hprod : n*(n+1) = 2*r*(r*k)^2 := by nlinarith only [hn]
  have hro := hr.odd_of_ne_two (by omega)
  have ho := hro.mul ((hro.mul hk).pow (n:=2))
  have h4 : ¬4 ∣ n*(n+1) := by
    rw [hprod, mul_assoc]
    obtain ⟨u,hu⟩ := ho
    rw [hu]
    omega
  have hgt : 2<n := by
    have hkpos : 1≤k := by obtain ⟨u,hu⟩ := hk; omega
    have hrk : 3≤r*k := Nat.mul_le_mul hr2 hkpos
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr2) (Nat.pow_le_pow_left hrk 2)
    by_contra! hb
    have hu := Nat.mul_le_mul hb (show n+1≤3 by omega)
    omega
  obtain ⟨a,ha,ha2,han⟩ := odd_prime_dvd hgt (fun h => h4 (dvd_mul_of_dvd_left h _))
  obtain ⟨b,hb,hb2,hbn⟩ := odd_prime_dvd (show 2<n+1 by omega) (fun h => h4 (dvd_mul_of_dvd_right h _))
  by_contra hthird
  have only_r {q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hd : q ∣ n*(n+1)) : q=r := by
    by_contra hqr
    rw [hprod] at hd
    rcases hq.dvd_mul.mp hd with hd'|hd'
    · rcases hq.dvd_mul.mp hd' with h|h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).1 h)
    · have hk' := (hq.dvd_of_dvd_pow hd').trans (dvd_mul_left (r*k) 2)
      exact hthird ⟨q,hq,mul_assoc 2 r k ▸ hk',hq2,hqr⟩
  have ea := only_r ha ha2 (dvd_mul_of_dvd_left han _)
  have eb := only_r hb hb2 (dvd_mul_of_dvd_right hbn _)
  have hd1 : r∣1 := by simpa using Nat.dvd_sub (eb ▸ hbn : r∣n+1) (ea ▸ han : r∣n)
  exact hr.ne_one (Nat.dvd_one.mp hd1)

private theorem from_oriented_gap {p r i j : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hr2 : 2 < r) (hne : p ≠ r) (hg : p^(2*i+3)+2=r^(2*j+3)) :
    ∃ s : Pell.Solution₁ ((p*r : ℕ) : ℤ), Pell.IsFundamental s ∧ Odd s.y.toNat ∧
      p*r ∣ s.y.toNat ∧ ¬ HasThird p r s.y.toNat := by
  let L := p^(2*i+3)
  let Y := p^(i+1)*r^(j+1)
  have ho (a k : ℕ) : a^(2*k+3) = a*(a^(k+1))^2 := by
    rw [show 2*k+3=(k+1)*2+1 by omega, pow_succ', pow_mul]
  have fac : L*(L+2)=p*r*Y^2 := by
    change p^(2*i+3)*(p^(2*i+3)+2)=p*r*Y^2
    rw [hg, ho, ho]
    dsimp [Y]
    ring
  have eqN : (L+1)^2=1+(p*r)*Y^2 := by nlinarith [fac]
  have eqZ : ((L : ℤ)+1)^2=1+((p*r : ℕ) : ℤ)*(Y : ℤ)^2 := by exact_mod_cast eqN
  let s : Pell.Solution₁ ((p*r : ℕ) : ℤ) := Pell.Solution₁.mk ((L : ℤ)+1) Y (by linarith only [eqZ])
  have hpO := hp.odd_of_ne_two (by omega)
  have hrO := hr.odd_of_ne_two (by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have heev : Even ((L : ℤ)+1) := by
    have hOL : Odd L := hpO.pow
    exact (show Odd (L : ℤ) by exact_mod_cast hOL).add_odd (by decide : Odd (1 : ℤ))
  have hgZ : (L : ℤ)+2=(r : ℤ)^(2*j+3) := by exact_mod_cast hg
  have hD := Nat.mul_le_mul hp2 hr2
  have hf : Pell.IsFundamental s := by
    apply fundamental_of_neighbors (by exact_mod_cast (show 3<p*r by omega)) s
      (show 1<(L : ℤ)+1 by exact_mod_cast (show 1<L+1 by omega))
      (show (0 : ℤ)<Y by exact_mod_cast hY) heev hp hr hne (a:=2*i+3) (b:=2*j+3)
    · change (L : ℤ)+1-1=(p : ℤ)^(2*i+3)
      rw [add_sub_cancel_right]
      exact_mod_cast (rfl : L=p^(2*i+3))
    · change (L : ℤ)+1+1=(r : ℤ)^(2*j+3)
      linarith only [hgZ]
  refine ⟨s, hf, ?_⟩
  change Odd Y ∧ p*r ∣ Y ∧ ¬ HasThird p r Y
  refine ⟨hpO.pow.mul hrO.pow, mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega)), ?_⟩
  rintro ⟨q,hq,hd,hqp,hqr⟩
  rcases hq.dvd_mul.mp hd with h|h
  · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))
  · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow h))

/-- Exact scope of the unrestricted question: a counterexample among fundamental
solutions is equivalent to an odd-odd gap of two for these two bases. -/
theorem gap_iff_fundamental_counterexample {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hr2 : 2 < r) (hne : p ≠ r) :
    (∃ i j : ℕ, p^(2*i+3)+2=r^(2*j+3) ∨ r^(2*j+3)+2=p^(2*i+3)) ↔
    ∃ s : Pell.Solution₁ ((p*r : ℕ) : ℤ), Pell.IsFundamental s ∧ Odd s.y.toNat ∧
      p*r ∣ s.y.toNat ∧ ¬ HasThird p r s.y.toNat := by
  constructor
  · rintro ⟨i,j,h|h⟩
    · exact from_oriented_gap hp hr hp2 hr2 hne h
    · have swap (y : ℕ) : HasThird r p y ↔ HasThird p r y := by
        unfold HasThird
        constructor <;> rintro ⟨q,hq,hd,ha,hb⟩ <;> exact ⟨q,hq,hd,hb,ha⟩
      let C (d : ℕ) := ∃ s : Pell.Solution₁ (d : ℤ), Pell.IsFundamental s ∧ Odd s.y.toNat ∧
        p*r ∣ s.y.toNat ∧ ¬ HasThird p r s.y.toNat
      have hc : C (r*p) := by
        dsimp only [C]
        simpa only [Nat.mul_comm r p, swap] using from_oriented_gap hr hp hr2 hp2 hne.symm h
      exact (congrArg C (Nat.mul_comm r p)).mp hc
  · rintro ⟨s,hf,hy,hd,hthird⟩
    have hxZ : (s.x.toNat : ℤ)=s.x := Int.toNat_of_nonneg hf.x_pos.le
    have hyZ : (s.y.toNat : ℤ)=s.y := Int.toNat_of_nonneg hf.2.1.le
    have hZ : (s.x.toNat : ℤ)^2=1+(p : ℤ)*r*(s.y.toNat : ℤ)^2 := by
      rw [hxZ,hyZ]
      simpa only [Nat.cast_mul] using s.prop_x
    have hn : s.x.toNat^2=1+p*r*s.y.toNat^2 := by exact_mod_cast hZ
    obtain ⟨hx,he,hypos⟩ := coordinates hp hr hp2 hr2 hy hn
    exact gap_of_no_third hp hr hne hx he hypos hn hd hthird

end A113609.ThirdPrime
