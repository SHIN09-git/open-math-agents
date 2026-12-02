import OriginalTarget

/-! # Covering residue classes for the smaller prime in A113609 -/
namespace A113609.ClassPell

/-- The product of 3, 5, 17, 257, 65537, 641, and 6700417. -/
def modulus : ℕ := 2 ^ 64 - 1

/-- This residue is 2 at the first six primes and −2 at 6700417. -/
def seed : ℕ := 12576017419215635147

/-- Reduce an exponent after exhibiting a multiplicative period. -/
theorem reduce_exponent {x d m : ℕ} (h : x ^ d ≡ 1 [MOD m]) (n : ℕ) :
    x ^ n ≡ x ^ (n % d) [MOD m] := by
  calc
    x ^ n = x ^ (d * (n / d) + n % d) := by rw [Nat.div_add_mod]
    _ = (x ^ d) ^ (n / d) * x ^ (n % d) := by rw [pow_add, pow_mul]
    _ ≡ 1 ^ (n / d) * x ^ (n % d) [MOD m] := (h.pow _).mul_right _
    _ = _ := by simp

private theorem even_exponent {q b : ℕ} (hq : q ≡ 2 [MOD 3]) (hb : q ^ b ≡ 1 [MOD 3]) :
    2 ∣ b := by
  have hs : q ^ 2 ≡ 1 [MOD 3] := (hq.pow 2).trans (by decide)
  have he := reduce_exponent hs b
  by_contra hn
  have hrem : b % 2 = 1 := by omega
  rw [hrem, pow_one] at he
  change q ^ b % 3 = q % 3 at he
  change q % 3 = 2 at hq
  change q ^ b % 3 = 1 at hb
  omega

private structure Row where
  q : ℕ        -- forced upper prime
  m : ℕ        -- second modulus
  e : ℕ        -- known divisor of the upper exponent
  k : ℕ        -- power tested at the second modulus

private def row (a : ℕ) : Row :=
  if a % 4 = 3 then ⟨5, 17, 2, 8⟩
  else if a % 8 = 5 then ⟨17, 257, 2, 16⟩
  else if a % 16 = 9 then ⟨257, 65537, 2, 32⟩
  else if a % 32 = 17 then ⟨65537, 641, 2, 64⟩
  else if a % 64 = 33 then ⟨641, 5, 1, 1⟩
  else ⟨6700417, 641, 1, 40⟩

private def sample (j : Fin 32) : ℕ := (seed ^ (2 * j.val + 1) + 2) % modulus

private def Row.Valid (c : Row) (n : ℕ) : Prop :=
  c.q ∣ modulus ∧ c.m ∣ modulus ∧ n ≡ 0 [MOD c.q] ∧
  (c.e = 1 ∨ (c.e = 2 ∧ c.q ≡ 2 [MOD 3] ∧ n ≡ 1 [MOD 3])) ∧
  c.q ^ (c.e * c.k) ≡ 1 [MOD c.m] ∧ ¬ n ^ c.k ≡ 1 [MOD c.m]

private instance (c : Row) (n : ℕ) : Decidable (c.Valid n) := by
  unfold Row.Valid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem certificate : ∀ j : Fin 32, (row (2 * j.val + 1)).Valid (sample j) := by
  decide +kernel

private theorem cover_prime (a : ℕ) : (row a).q.Prime := by
  unfold row
  repeat' split
  all_goals norm_num

private theorem reject {c : Row} {n w r b : ℕ} (hq : c.q.Prime) (ok : c.Valid w) (h : n ≡ w [MOD modulus])
    (hr : r.Prime) : n ≠ r ^ b := by
  rintro eq
  obtain ⟨hqM, hmM, hwq, cases, order, target⟩ := ok
  have hd : c.q ∣ n := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hqM).trans hwq)
  have heq : c.q = r := (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow (eq ▸ hd))
  rw [← heq] at eq
  have he : c.e ∣ b := by
    rcases cases with h1 | ⟨h2, hq3, hw3⟩
    · simp [h1]
    · rw [h2]
      apply even_exponent hq3
      rw [← eq]
      exact (h.of_dvd (by decide : 3 ∣ modulus)).trans hw3
  obtain ⟨d, hd⟩ := he
  have hn : n ^ c.k ≡ 1 [MOD c.m] := by
    calc
      n ^ c.k = (c.q ^ (c.e * c.k)) ^ d := by
        rw [eq, hd, ← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≡ 1 ^ d [MOD c.m] := order.pow d
      _ = 1 := one_pow d
  exact target (((h.of_dvd hmM).pow c.k).symm.trans hn)

/-- Every odd power in each of the indicated classes has a successor at
distance two that cannot be a prime power, even with upper exponent one. -/
theorem odd_power_excluded {p r a b t : ℕ} (hp : p ≡ seed ^ t [MOD modulus])
    (ht : Odd t) (ha : Odd a) (hr : r.Prime) : p ^ a + 2 ≠ r ^ b := by
  have h64 : seed ^ 64 ≡ 1 [MOD modulus] := by decide +kernel
  have hpow : p ^ a ≡ seed ^ ((t * a) % 64) [MOD modulus] := by
    exact ((hp.pow a).trans (by rw [← pow_mul])).trans (reduce_exponent h64 _)
  let j : Fin 32 := ⟨(t * a % 64) / 2, by omega⟩
  have hodd : Odd (t * a) := ht.mul ha
  obtain ⟨k, hk⟩ := hodd
  have hj : (t * a) % 64 = 2 * j.val + 1 := by dsimp [j]; omega
  rw [hj] at hpow
  apply reject (cover_prime _) (certificate j) _ hr
  exact (hpow.add_right 2).trans (by simp [sample, Nat.ModEq])

/-- Witness-preserving version of the earlier lower-square reduction. -/
theorem large_gap_odd_lower {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (hlarge : 25 < p)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (gap : p ^ a + 2 = r ^ b) : Odd a := by
  have hd₁ : p ∣ p ^ a := dvd_pow_self p (by omega)
  have hd₂ : r ∣ r ^ b := dvd_pow_self r (by omega)
  have hne : p ≠ r := by
    rintro rfl
    have hd : p ∣ 2 := (Nat.dvd_add_right hd₁).mp (gap ▸ hd₂)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have r_odd : Odd r := by
    rcases hr.eq_two_or_odd' with h | h
    · subst r
      have hpodd := hp.odd_of_ne_two (by omega)
      have hN : Odd (p ^ a + 2) := (hpodd.pow).add_even (by decide)
      rw [gap] at hN
      exact False.elim ((Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hd₂))
    · exact h
  have hr2 : 2 < r := by obtain ⟨k,hk⟩ := r_odd; have := hr.two_le; omega
  by_contra hn
  have hEven := Nat.not_odd_iff_even.mp hn
  have hcop := GeneralGap.exponents_coprime hp.pos (by omega : 0 < a) gap
  have hbOdd : Odd b := by
    by_contra h
    have d := Nat.dvd_gcd (even_iff_two_dvd.mp hEven)
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))
    rw [hcop.gcd_eq_one] at d
    omega
  obtain ⟨i, hi⟩ := hEven
  obtain ⟨j, hj⟩ := hbOdd
  have hA : a = 2 * (i - 1 + 1) := by omega
  have hB : b = 2 * (j - 1) + 3 := by omega
  have h25 := GeneralGap.lower_square hp hr (by omega) hr2 hne (hA ▸ hB ▸ gap)
  rw [← hA] at h25
  have hd : p ∣ 25 := h25 ▸ hd₁
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) hd)

/-- The complete original restriction for each prime in a covered class. -/
theorem no_gap_in_class {p t : ℕ} (hp : p.Prime) (hlarge : 25 < p)
    (ht : Odd t) (hm : p ≡ seed ^ t [MOD modulus]) :
    ∀ r a b : ℕ, r.Prime → 2 ≤ a → 2 ≤ b → p ^ a + 2 ≠ r ^ b := by
  intro r a b hr ha hb gap
  exact odd_power_excluded hm ht (large_gap_odd_lower hp hr hlarge ha hb gap) hr gap

private theorem member_mod_three {p t : ℕ} (ht : Odd t) (hm : p ≡ seed ^ t [MOD modulus]) :
    p % 3 = 2 := by
  have ht1 : t % 2 = 1 := by obtain ⟨k,hk⟩ := ht; omega
  have h := reduce_exponent (x := seed) (d := 2) (m := 3) (by decide) t
  rw [ht1, pow_one] at h
  exact ((hm.of_dvd (by decide : 3 ∣ modulus)).trans h).trans (by decide : seed ≡ 2 [MOD 3])

/-- Each odd power of the seed gives an unbounded class of excluded primes. -/
theorem unbounded (t B : ℕ) (ht : Odd t) :
    ∃ p > max B 100000, p.Prime ∧ p % 3 = 2 ∧ p ≡ seed ^ t [MOD modulus] ∧
      ∀ r a b : ℕ, r.Prime → 2 ≤ a → 2 ≤ b → p ^ a + 2 ≠ r ^ b := by
  have hc : seed.Coprime modulus := by decide +kernel
  obtain ⟨p, hB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 100000)
    (by decide : modulus ≠ 0) (hc.pow_left t)
  exact ⟨p, hB, hp, member_mod_three ht hm, hm, no_gap_in_class hp (by omega) ht hm⟩

set_option maxRecDepth 8192 in
theorem distinct_classes : Function.Injective
    (fun j : Fin 32 => seed ^ (2 * j.val + 1) % modulus) := by
  change ∀ i j : Fin 32, seed ^ (2 * i.val + 1) % modulus =
    seed ^ (2 * j.val + 1) % modulus → i = j
  decide +kernel

private def lift24 (j : Fin 4) : ℕ := seed + 2 * ((j.val + 3) % 4) * modulus

/-- In particular the exclusion is unbounded in *each* of 5, 11, 17, 23 mod 24. -/
theorem unbounded_in_each_mod24 (j : Fin 4) (B : ℕ) :
    ∃ p > max B 100000, p.Prime ∧ p % 24 = 5 + 6 * j.val ∧ p ≡ seed [MOD modulus] ∧
      ∀ r a b : ℕ, r.Prime → 2 ≤ a → 2 ≤ b → p ^ a + 2 ≠ r ^ b := by
  have checks : ∀ i : Fin 4, (lift24 i).Coprime (8 * modulus) ∧
      lift24 i ≡ seed [MOD modulus] ∧ lift24 i % 24 = 5 + 6 * i.val := by decide +kernel
  obtain ⟨hc, hseed, h24⟩ := checks j
  obtain ⟨p, hB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 100000)
    (by decide : 8 * modulus ≠ 0) hc
  have hm₁ := (hm.of_dvd (by decide : modulus ∣ 8 * modulus)).trans hseed
  have hm₂ := hm.of_dvd (by decide : 24 ∣ 8 * modulus)
  change p % 24 = lift24 j % 24 at hm₂
  exact ⟨p, hB, hp, hm₂.trans h24, hm₁, no_gap_in_class hp (by omega) (t := 1)
    (by decide) (by simpa using hm₁)⟩

/-- There are also arbitrarily large primes, even in 23 mod 24, for which
every odd lower power plus two is 1 modulo the entire covering modulus. -/
theorem unbounded_outside (B : ℕ) :
    ∃ p > max B 100000, p.Prime ∧ p % 24 = 23 ∧
      ∀ a : ℕ, Odd a → p ^ a + 2 ≡ 1 [MOD modulus] := by
  have hc : (8*modulus-1).Coprime (8*modulus) := by decide +kernel
  obtain ⟨p, hB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 100000)
    (by decide : 8*modulus ≠ 0) hc
  have h24 := hm.of_dvd (by decide : 24 ∣ 8*modulus)
  change p % 24 = (8*modulus-1)%24 at h24
  refine ⟨p, hB, hp, h24.trans (by decide), ?_⟩
  intro a ha
  have h := reduce_exponent (x := 8*modulus-1) (d := 2) (m := modulus) (by decide) a
  obtain ⟨j,hj⟩ := ha
  rw [show a%2=1 by omega, pow_one] at h
  have hm' := hm.of_dvd (by decide : modulus ∣ 8*modulus)
  exact (((hm'.pow a).trans h).add_right 2).trans (by decide)

end A113609.ClassPell
