import ThreePrime

/-! # Bounds for the leading prime power and an explicit family for the prefix 3573 -/

namespace A067599Three

open OeisA67599

/-- If the two larger primes occur once, only finitely many first prime powers can occur. -/
theorem seed_window {p q r a₁ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (h : a (p^a₁*q*r) = p^a₁*q*r) :
    100*(p*place a₁+a₁+1) < p^a₁ ∧ p^a₁ ≤ 10000*(p*place a₁+a₁)+1110 := by
  have fix' : a (p^a₁*q^1*r) = p^a₁*q^1*r := by simpa using h
  obtain ⟨hl,hu⟩ := prefix_window hp hq hr hpq hqr ha (by decide : 0 < 1) fix'
  let A := p*place a₁+a₁
  change 10*((A*place q+q)*10+1)+10 < p^a₁*q^1 at hl
  change p^a₁*q^1 ≤ 100*((A*place q+q)*10+1)+10 at hu
  rw [pow_one] at hl hu
  have hbig : q ≤ place q := (Nat.lt_base_pow_length_digits (m:=q) (by decide : 1 < 10)).le
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    ((Nat.lt_digits_length_iff (by decide : 1 < 10) q).2 (by simp; exact hq.pos)))
  have hsmall : place q ≤ 10*q := by
    have hq' := (Nat.lt_digits_length_iff (by decide : 1 < 10) q).1
      (show d < (Nat.digits 10 q).length by omega)
    simp only [place,hd,pow_succ]
    omega
  change 100*(A+1) < p^a₁ ∧ p^a₁ ≤ 10000*A+1110
  constructor
  · by_contra! hx
    have X := Nat.mul_le_mul_right q hx
    have Y := Nat.mul_le_mul_left A hbig
    nlinarith only [hl,X,Y]
  · apply Nat.le_of_mul_le_mul_right _ hq.pos
    have Y := Nat.mul_le_mul_left A hsmall
    have qq := hq.two_le
    nlinarith only [hu,Y,qq]

private abbrev F := ZMod 83339

private theorem powVal {s v : ℕ} (h : 10^s%83339 = v%83339) : (10:F)^s = (v:F) := by
  have hh := (ZMod.natCast_eq_natCast_iff' (10^s) v 83339).mpr h
  push_cast at hh
  exact hh

private theorem period : (10:F)^83338 = 1 :=
  powVal (v:=1) (by decide +kernel)

private theorem ten_order : orderOf (10 : F) = 83338 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) period
  intro p hp hd
  have hh : p ∣ 2*41669 := hd
  rcases hp.dvd_mul.mp hh with h | h
  · have := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h
    subst p
    rw [powVal (s:=83338/2) (v:=83338) (by decide +kernel)]
    decide +kernel
  · have := (Nat.dvd_prime_two_le (show Nat.Prime 41669 by norm_num1) hp.two_le).mp h
    subst p
    rw [powVal (s:=83338/41669) (v:=100) (by decide +kernel)]
    decide +kernel

/-- Exactly the lengths that give an integer for the prefix 3573. -/
theorem family_lengths (d : ℕ) :
    83339 ∣ 35730*10^d+1 ↔ d%83338 = 12460 := by
  have base : (35730:F)*(10:F)^12460+1 = 0 := by
    rw [powVal (s:=12460) (v:=23299) (by decide +kernel)]
    decide +kernel
  have fin : IsOfFinOrder (10:F) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨83338, by decide, period⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have poweq : (10:F)^d = (10:F)^12460 ↔ d%83338 = 12460 := by
    rw [fin.pow_inj_mod,ten_order]
  rw [←poweq]
  constructor
  · intro h
    have same : (35730:F)*10^d = 35730*10^12460 := add_right_cancel (h.trans base.symm)
    have inv : (60040:F)*35730 = 1 := by decide +kernel
    simpa only [←mul_assoc,inv,one_mul] using congrArg ((60040:F)*·) same
  · intro h
    exact (congrArg (fun x : F => 35730*x+1) h).trans base

/-- The last-prime candidate with 12460 + 83338 t decimal digits. -/
def familyR (t : ℕ) := (35730*10^(12460+83338*t)+1)/83339

private theorem ratio_width {r v : ℕ} (hm : 83339*r = 357300*10^v+1) (hv : 1 ≤ v) :
    (Nat.digits 10 r).length = v+1 ∧ 7 < r := by
  have hB : 10 ≤ 10^v := (show 10^1 ≤ 10^v from Nat.pow_le_pow_right (by decide) hv)
  have hl : 10^v ≤ r := by omega
  have hu : r < 10^v*10 := by omega
  have h₁ := (Nat.lt_digits_length_iff (by decide : 1<10) r).2 hl
  have h₂ := (Nat.digits_length_le_iff (by decide : 1<10) r).2
    (show r < 10^(v+1) by simpa only [pow_succ] using hu)
  omega

private theorem family_value (t : ℕ) :
    83339*familyR t = 35730*10^(12460+83338*t)+1 ∧
    (Nat.digits 10 (familyR t)).length = 12460+83338*t ∧ 7 < familyR t := by
  let v := 12459+83338*t
  let r := familyR t
  have dv : 12460+83338*t = v+1 := by dsimp [v]; omega
  have hd := (family_lengths (12460+83338*t)).mpr (by omega)
  have hm : 83339*r = 35730*10^(12460+83338*t)+1 := by
    exact Nat.mul_div_cancel' hd
  have H : 83339*r = 357300*10^v+1 := by
    simpa only [dv,pow_succ,show ∀ x : ℕ, 35730*(x*10) = 357300*x by intro x; omega] using hm
  obtain ⟨hw,hgt⟩ := ratio_width H (by dsimp [v]; omega)
  exact ⟨hm,hw.trans dv.symm,hgt⟩

/-- A prime from the family gives a fixed point with factorization 3^5 * 7^3 * r. -/
theorem family_solution (t : ℕ) (hr : (familyR t).Prime) :
    a (3^5*7^3*familyR t) = 3^5*7^3*familyR t := by
  obtain ⟨hm,hw,hgt⟩ := family_value t
  apply (last_prime_iff (p:=3) (q:=7) (a₁:=5) (b:=3) (by decide) (by decide) hr
    (by decide) hgt (by decide) (by decide)).mpr
  change 83339*familyR t = 35730*10^(Nat.digits 10 (familyR t)).length+1
  rwa [hw]

/-- The family includes every fixed point with the prescribed first two prime powers. -/
theorem prefix_3573_iff {r : ℕ} (hr : r.Prime) (hgt : 7 < r) :
    a (3^5*7^3*r) = 3^5*7^3*r ↔ ∃ t, r = familyR t := by
  constructor
  · intro h
    have eq := (last_prime_iff (p:=3) (q:=7) (a₁:=5) (b:=3) (by decide) (by decide) hr
      (by decide) hgt (by decide) (by decide)).mp h
    let d := (Nat.digits 10 r).length
    change 83339*r = 35730*10^d+1 at eq
    have hd := (family_lengths d).mp ⟨r,eq.symm⟩
    have dec := Nat.mod_add_div d 83338
    have hv : d = 12460+83338*(d/83338) := by omega
    refine ⟨d/83338,?_⟩
    unfold familyR
    rw [←hv,←eq,Nat.mul_div_cancel_left _ (by decide)]
  · rintro ⟨t,rfl⟩
    exact family_solution t hr

/-- The first two admissible lengths produce composite integers. -/
theorem first_two_composite : ¬(familyR 0).Prime ∧ ¬(familyR 1).Prime := by
  constructor
  · intro hp
    have h := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 17)).mp (by decide +kernel)
    exact (show 17 ≠ familyR 0 by decide +kernel) h
  · intro hp
    have h := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 7187)).mp (by decide +kernel)
    exact (show 7187 ≠ familyR 1 by decide +kernel) h

end A067599Three

#print axioms A067599Three.family_lengths
#print axioms A067599Three.seed_window
#print axioms A067599Three.prefix_3573_iff
#print axioms A067599Three.family_solution
#print axioms A067599Three.first_two_composite
