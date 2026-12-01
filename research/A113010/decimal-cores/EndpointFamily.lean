import EndpointDigits

/-! A uniform decimal suffix at the lower endpoints, and the size required of any
suffix-only exclusion at later endpoints. -/
namespace A113010Gap

private theorem first_order (q : ℤ) (s : ℕ) :
    (1-q)^s ≡ 1-(s : ℤ)*q [ZMOD q^2] := by
  induction s with
  | zero => simp [Int.ModEq]
  | succ s ih =>
    rw [pow_succ (1-q) s]
    refine (ih.mul_right (1-q)).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(s:ℤ), ?_⟩
    push_cast
    ring

/-- For any even q ≥ 2 the last two base-q blocks of (q-1)^(q-1) are q-2 and q-1. -/
theorem reduced_remainder {q : ℕ} (hq : 2 ≤ q) (hev : Even q) :
    (q-1)^(q-1) % q^2 = q^2-q-1 := by
  have hodd : Odd (q-1) := by
    obtain ⟨v,hv⟩ := hev
    exact ⟨v-1, by omega⟩
  have hsq : q+1 ≤ q^2 := by nlinarith [Nat.mul_le_mul_left q hq]
  have hcast : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by omega
  have hcast2 : ((q^2-q-1:ℕ):ℤ) = (q:ℤ)^2-q-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hm := (first_order (q:ℤ) (q-1)).neg
  rw [hcast] at hm
  have hn : (q-1)^(q-1) ≡ q^2-q-1 [MOD q^2] := by
    apply Int.natCast_modEq_iff.mp
    push_cast only [Nat.cast_pow]
    rw [hcast, hcast2, show (q:ℤ)-1 = -(1-(q:ℤ)) by ring, hodd.neg_pow]
    convert hm using 1
    ring
  change (q-1)^(q-1) % q^2 = (q^2-q-1) % q^2 at hn
  exact hn.trans (Nat.mod_eq_of_lt (by omega))

private theorem sum_chunk (a b k : ℕ) (ha : a < 10^k) :
    digitSum (a+10^k*b) = digitSum a + digitSum b := by
  have h := digitSum_split (a+10^k*b) k
  simpa [Nat.add_mul_div_left, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha,
    Nat.pow_pos (by decide : 0 < 10)] using h.symm

private theorem nines_sum (m : ℕ) : digitSum (10^m-1) = 9*m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hp : 0 < 10^m := by positivity
    have h : 10^(m+1)-1 = 9 + 10^1*(10^m-1) := by rw [pow_succ]; omega
    rw [h, sum_chunk _ _ _ (by decide), ih, show digitSum 9 = 9 by decide]
    omega

private theorem nines_pred_sum (m : ℕ) (hm : 0 < m) :
    digitSum (10^m-2) = 9*m-1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hp : 0 < 10^v := by positivity
  have h : 10^(v+1)-2 = 8+10^1*(10^v-1) := by rw [pow_succ]; omega
  rw [h, sum_chunk _ _ _ (by decide), nines_sum, show digitSum 8 = 8 by decide]
  omega

/-- After stripping the zeros the last 2m decimal positions are all 9, except for an
8 in position m (indexing from zero). Their sum is exactly 18m-1. -/
theorem lower_suffix_formula (m : ℕ) (hm : 0 < m) :
    let q := 10^m
    (q-1)^(q-1) % 10^(2*m) = q^2-q-1 ∧
    digitSum ((q-1)^(q-1) % 10^(2*m)) = 18*m-1 := by
  let q := 10^m
  change (q-1)^(q-1) % 10^(2*m) = q^2-q-1 ∧ _
  have hq : 10 ≤ q := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ m from hm)
  have hev : Even q := (show Even (10:ℕ) by decide).pow_of_ne_zero hm.ne'
  have hp : 10^(2*m) = q^2 := by dsimp [q]; rw [Nat.mul_comm 2 m, pow_mul]
  rw [hp, reduced_remainder (by omega) hev]
  refine ⟨rfl, ?_⟩
  have hn : q^2-q-1 = q-1+q*(q-2) := by
    have h₂ : q-2+2=q := by omega
    have hsq : q+1 ≤ q^2 := by nlinarith [Nat.mul_le_mul_left q (show 2 ≤ q by omega)]
    have hh := congrArg (q*·) h₂
    rw [Nat.mul_add] at hh
    nlinarith only [hh, show q-1+1=q by omega, show q^2-q-1+q+1=q^2 by omega]
  rw [hn, sum_chunk (q-1) (q-2) m (by change q-1 < q; omega), nines_sum, nines_pred_sum _ hm]
  omega

/-- A successful single suffix must contain more than s/9 digits. -/
theorem necessary_suffix_length {a s k : ℕ}
    (h : s < digitSum (a^s % 10^k)) : s/9 < k := by
  have := suffix_capacity (a^s) k
  omega

private theorem exponential_margin (m : ℕ) (hm : 2 ≤ m) : 18*m+2 ≤ 10^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- Even when the symbolic suffix grows with m, neither short suffix can itself
exceed the required endpoint exponent. The right-hand assertion holds for every N. -/
theorem short_suffixes_below_targets (m N : ℕ) (hm : 2 ≤ m) :
    digitSum ((10^m-1)^(10^m-1) % 10^(2*m)) < 10^m-1 ∧
    digitSum (N % 10^(m+1)) < 10^m+13 := by
  have h := exponential_margin m hm
  have hl := (lower_suffix_formula m (by omega)).2
  have hr := suffix_capacity N (m+1)
  omega

private theorem later_growth (t : ℕ) (ht : 2 ≤ t) : t+98 ≤ 10^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

/-- From the second interval onward either endpoint would need over 10^97 suffix
digits for this particular one-suffix test, even if every digit used were 9. -/
theorem later_suffix_limit (t : ℕ) (ht : 2 ≤ t) (a k s : ℕ)
    (hs : 10^(10^t-t)-1 ≤ s) (h : s < digitSum (a^s % 10^k)) :
    (10^98-1)/9 < k := by
  have hw := later_growth t ht
  have hE := Nat.pow_le_pow_right (by decide : 0 < 10) (show 98 ≤ 10^t-t by omega)
  have hk := necessary_suffix_length h
  omega

private theorem upper_residues {w m c : ℕ} (hm : 2 ≤ m) (hw : m+1 ≤ w)
    (h2 : 2 ∣ c) (h5 : c.Coprime 5) :
    (10^w+c)^(10^m+13) ≡ 0 [MOD 2^(m+1)] ∧
    (10^w+c)^(10^m+13) ≡ c^13 [MOD 5^(m+1)] := by
  have h₂B : 2 ∣ 10^w := (by decide : 2 ∣ 10).trans (dvd_pow_self _ (by omega))
  have hs : m+1 ≤ 10^m+13 := by
    have hh := (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) m)
    omega
  constructor
  · apply Nat.modEq_zero_iff_dvd.mpr
    exact (pow_dvd_pow 2 hs).trans (pow_dvd_pow_of_dvd (dvd_add h₂B h2) _)
  · have h₅B : 5^(m+1) ∣ 10^w :=
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (m+1)).trans (pow_dvd_pow 10 hw)
    have hD : 10^w+c ≡ c [MOD 5^(m+1)] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr h₅B).add_right c
    have hphi : (5^(m+1)).totient ∣ 10^m := by
      rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
      obtain ⟨z,hz⟩ := (show 4 ∣ 2^m from pow_dvd_pow 2 hm)
      refine ⟨z, ?_⟩
      calc
        10^m = 5^m*2^m := mul_pow 5 2 m
        _ = 5^m*(5-1)*z := by rw [hz]; ring
    obtain ⟨z,hz⟩ := hphi
    have he : c^(10^m) ≡ 1 [MOD 5^(m+1)] := by
      rw [hz,pow_mul]
      simpa using (Nat.ModEq.pow_totient (h5.pow_right (m+1))).pow z
    refine (hD.pow _).trans ?_
    rw [pow_add c (10^m) 13]
    simpa using he.mul_right (c^13)

/-- Together these residues determine all of the last m+1 digits (m=w-t) by CRT. -/
theorem upper_suffix_formula (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let m := w-t
    let c := 13*w+6
    (10^w+c)^(10^m+13) ≡ 0 [MOD 2^(m+1)] ∧
    (10^w+c)^(10^m+13) ≡ c^13 [MOD 5^(m+1)] := by
  dsimp only
  have hh : t+2 ≤ 10^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have h₁ : 2 ∣ 10^t := (by decide : 2 ∣ 10).trans (dvd_pow_self _ ht.ne')
  have h₂ : 5 ∣ 10^t := (by decide : 5 ∣ 10).trans (dvd_pow_self _ ht.ne')
  apply upper_residues (by omega) (by omega)
  · omega
  · apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 _ |>.symm
    omega

end A113010Gap
