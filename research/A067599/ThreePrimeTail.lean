import ThreePrime
import ThreePrimeGrid

/-!
# Excluding a repeated largest prime

The finite checks below use kernel reduction. For a square with a linear middle
factor, integer division recovers that factor. In the remaining cases a monotone
comparison locates any root in each possible decimal interval.
-/

namespace A067599Three

open OeisA67599

open Check

private theorem width {x L : ℕ} (hx : 0 < x) (hu : x < 10^L) :
    ∃ u < L, place x = 10^(u+1) ∧ 10^u ≤ x ∧ x < 10^(u+1) := by
  have hl : 0 < (Nat.digits 10 x).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 (by simp; omega)
  obtain ⟨u, hu'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hmax := (Nat.digits_length_le_iff (by decide : 1 < 10) x).2 hu
  refine ⟨u, by omega, by simp [place,hu'], ?_, ?_⟩
  · exact (Nat.lt_digits_length_iff (by decide : 1 < 10) x).1 (by omega)
  · simpa [hu'] using (Nat.lt_base_pow_length_digits (m:=x) (by decide : 1 < 10))

private theorem short_correct {x : ℕ} (hx : 0 < x) (hu : x < 10000) : place x = shortPlace x := by
  obtain ⟨v,hv,hh,hl,hr⟩ := width (L:=4) hx hu
  interval_cases v <;> norm_num [shortPlace] at * <;> split_ifs <;> omega

private theorem two_of_even {p q r i j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : 2 ∣ p^(i+1)*q^(j+1)*r^(k+1)) : p = 2 := by
  have uniq {z v : ℕ} (hz : z.Prime) (hd : 2 ∣ z^v) : 2 = z :=
    (Nat.dvd_prime_two_le hz (by decide)).mp (Nat.prime_two.dvd_of_dvd_pow hd)
  have h2 := hp.two_le
  rcases Nat.prime_two.dvd_mul.mp he with h | h
  · rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (uniq hp h).symm
    · have := uniq hq h; omega
  · have := uniq hr h; omega

private theorem square_excluded {q r i : ℕ} (hq : q.Prime) (hr : r.Prime) (hpq : 2 < q)
    (hqr : q < r) (hi : i < 22) (rcap : r ≤ 222222)
    (eqn : 2^(i+1)*q*r^2 = ((((2*place (i+1)+(i+1))*place q+q)*10+1)*place r+r)*10+2) :
    False := by
  let a := i+1
  let A := 2*shortPlace a+a
  have hs := short_correct (x:=i+1) (by omega) (by omega)
  change 2^a*q*r^2 = ((((2*place a+a)*place q+q)*10+1)*place r+r)*10+2 at eqn
  rw [hs] at eqn
  change 2^a*q*r^2 = (((A*place q+q)*10+1)*place r+r)*10+2 at eqn
  obtain ⟨d,hd, hv, rl, ru⟩ := width (L:=6) hr.pos (by norm_num; omega)
  obtain ⟨u,hu, hQ, ql, qu⟩ := width (L:=6) hq.pos (by norm_num; omega)
  let V := 10^(d+1)
  let Q := 10^(u+1)
  change place r = V at hv
  change place q = Q at hQ
  rw [hv,hQ] at eqn
  have hQle : Q ≤ 10*q := by dsimp [Q]; rw [pow_succ]; omega
  have vr : r < V := ru
  have vq : V ≤ q*V := by simpa using Nat.mul_le_mul_right V hq.pos
  have z : 2^a*r^2 ≤ (1000*A+122)*V := by
    apply Nat.le_of_mul_le_mul_right _ hq.pos
    have ht := Nat.mul_le_mul_right (100*A*V) hQle
    nlinarith only [ht,eqn,vr,vq]
  have rh : r ≤ (((1000*A+122)*V/2^a).sqrt) := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^a)).mpr
    nlinarith only [z]
  have checked := use_below (use_segment (use_below (use_below squares_checked hi) hd)
    rl (le_min (by omega : r ≤ V-1) rh)) hu
  change squareMiss a V r Q = true at checked
  let den := 2^a*r^2-100*V
  let num := (100*A*Q+10)*V+10*r+2
  have splitEq : 2^a*r^2*q = 100*V*q+num := by
    calc 2^a*r^2*q = 2^a*q*r^2 := by ring
         _ = _ := eqn.trans (by dsimp [num]; ring)
  have posNum : 0 < num := by dsimp [num]; omega
  have hden : 100*V < 2^a*r^2 := by
    exact Nat.lt_of_mul_lt_mul_right (show (100*V)*q < (2^a*r^2)*q by omega)
  have hdpos : 0 < den := by dsimp [den]; omega
  have hprod : den*q = num := by
    have T := congrArg (· * q) (Nat.sub_add_cancel hden.le)
    dsimp [den]
    nlinarith only [T,splitEq]
  have hdiv : num / den = q := by rw [←hprod, Nat.mul_div_cancel_left _ hdpos]
  change decide (¬(den*(num/den) = num ∧ 2 < num/den ∧ num/den < r ∧ Q/10 ≤ num/den ∧ num/den < Q)) = true at checked
  rw [hdiv] at checked
  apply (of_decide_eq_true checked) ⟨hprod,hpq,hqr,?_,qu⟩
  simpa [Q,pow_succ] using ql

private theorem scaled_power {m x y : ℕ} (k : ℕ) (h : x ≤ y) :
    m*x^(k+1)*y ≤ m*y^(k+1)*x := by
  have hh := Nat.mul_le_mul_left (m*x*y) (Nat.pow_le_pow_left h k)
  simp only [pow_succ]
  nlinarith only [hh]

private theorem compare_below {m z r t k : ℕ} (hz : 0 < z)
    (eqn : m*r^(k+1) = 10*r+z) (ht : t < r) : m*t^(k+1) < 10*t+z := by
  have hs := scaled_power (m:=m) k ht.le
  rw [eqn] at hs
  have hlt := Nat.mul_lt_mul_of_pos_left ht hz
  by_contra! h
  have hh := Nat.mul_le_mul_right r h
  nlinarith only [hs,hh,hlt]

private theorem compare_above {m z r t k : ℕ} (hz : 0 < z)
    (eqn : m*r^(k+1) = 10*r+z) (ht : r < t) : 10*t+z < m*t^(k+1) := by
  have hs := scaled_power (m:=m) k ht.le
  rw [eqn] at hs
  have hlt := Nat.mul_lt_mul_of_pos_left ht hz
  by_contra! h
  have hh := Nat.mul_le_mul_right r h
  nlinarith only [hs,hh,hlt]

private theorem root_present {m z r k : ℕ} (hz : 0 < z) (eqn : m*r^(k+1) = 10*r+z)
    (fuel lo hi : ℕ) (hl : lo ≤ r) (hu : r ≤ hi) : rootMiss m (k+1) z fuel lo hi = false := by
  have left {x : ℕ} (hx : x ≤ r) : m*x^(k+1) ≤ 10*x+z := by
    rcases hx.lt_or_eq with hh | rfl
    · exact (compare_below hz eqn hh).le
    · exact eqn.le
  have right {x : ℕ} (hx : r ≤ x) : 10*x+z ≤ m*x^(k+1) := by
    rcases hx.lt_or_eq with hh | rfl
    · exact (compare_above hz eqn hh).le
    · exact eqn.ge
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    have skip : ¬(hi < lo ∨ 10*lo+z < m*lo^(k+1) ∨ m*hi^(k+1) < 10*hi+z) := by
      have := left hl
      have := right hu
      omega
    simp only [rootMiss, if_neg skip]
    split_ifs with h₁ h₂
    · apply ih _ _ _ hu
      by_contra! hc
      have := right (show r ≤ (lo+hi)/2 by omega)
      omega
    · apply ih _ _ hl
      by_contra! hc
      have := left (show (lo+hi)/2 ≤ r by omega)
      omega
    · rfl

/-- In every fixed point with exactly three prime factors, the greatest one occurs once. -/
theorem largest_exponent_one {p q r a₁ b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (hb : 0 < b) (hc : 0 < c)
    (h : a (p^a₁*q^b*r^c) = p^a₁*q^b*r^c) : c = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  by_contra! hne
  obtain ⟨full,bp,bq,br,hi,hj,hk⟩ := exponent_bounds hp hq hr hpq hqr h
  have eqn := h.symm.trans (three_encoding i j k hp hq hr hpq hqr)
  have hk1 : 0 < k := by omega
  have hplace : place (k+1) = 10 := by
    rw [short_correct (by omega) (by omega)]
    simp [shortPlace,show k+1<10 by omega]
  rw [hplace] at eqn
  have p2 : k=1 → p=2 := by
    rintro rfl
    apply two_of_even hp hq hr hpq hqr
    rw [eqn]
    omega
  have rsmall : 2 ≤ k → r < 1000 := by
    intro hk2
    have hh := Nat.pow_le_pow_right hr.pos hk2
    by_contra! hl
    have H := Nat.mul_le_mul hl hl
    nlinarith only [H,hh,br,show k+1≤9 by omega]
  have rcap : r ≤ if k=1 then 222222 else 999 := by
    split_ifs with hh
    · simpa [hh] using br
    · have := rsmall (by omega); omega
  by_cases sq : k=1 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := sq
    have hh := p2 rfl
    subst p
    apply square_excluded hq hr hpq hqr hi (by simpa using rcap)
    simpa only [pow_one,show place (0+1) = 10 by decide +kernel] using eqn
  have pqcap : p < 1000 ∧ q < 2000 := by
    by_cases kk : k=1
    · have pp := p2 kk
      have jpos : 1 ≤ j := by omega
      have hqj := Nat.pow_le_pow_right hq.pos jpos
      simp only [pow_one] at hqj
      have hpi : i+1 ≤ p^i := le_trans (Nat.succ_le_of_lt (show i < 2^i from Nat.lt_two_pow_self))
        (Nat.pow_le_pow_left hp.two_le i)
      have bound : q^j*r ≤ 222222*(j+1) := by
        apply Nat.le_of_mul_le_mul_left (c:=i+1) _ (by omega)
        have X := Nat.mul_le_mul_right (q^j*r) hpi
        subst k
        simp only [pow_one] at full
        nlinarith only [X,full]
      have sqBound : q*q ≤ 222222*(j+1) := le_trans (Nat.mul_le_mul hqj hqr.le) bound
      constructor
      · omega
      · by_contra! hbig
        have H := Nat.mul_le_mul hbig hbig
        nlinarith only [H,sqBound,show j+1≤13 by omega]
    · have := rsmall (by omega); omega
  have smallP : p^i*(p+1)^j*(p+2)^k ≤ 111111*(i+1)*(j+1)*(k+1) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq j))
      (Nat.pow_le_pow_left (show p+2≤r by omega) k)).trans full
  have smallQ : p^i*q^j*(q+1)^k ≤ 111111*(i+1)*(j+1)*(k+1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqr k)).trans full
  have U := nonlinear_checked pqcap.1 hk hi
  have noSkip : ¬(p<2 ∨ candidate p=false ∨ k=0 ∨ (k=1 ∧ p≠2) ∨ 111111*(i+1)<p^i) := by
    have hk0 : k≠0 := by omega
    have := Nat.not_lt.mpr hp.two_le
    have := Nat.not_lt.mpr bp
    have hcand : candidate p ≠ false := by simp [candidate_of_prime hp]
    tauto
  simp only [nonlinearAt, if_neg noSkip] at U
  have W := use_below U hj
  simp only [if_neg (show ¬((k=1 ∧ j=0) ∨ 111111*(i+1)*(j+1)*(k+1)<p^i*(p+1)^j*(p+2)^k) by omega)] at W
  have V := scan_use hq smallQ 2000 (p+1) hpq (by omega) W
  have rlim : r < 10^6 := by split_ifs at rcap <;> norm_num <;> omega
  obtain ⟨d,hd,hv,rl,ru⟩ := width hr.pos rlim
  have eqr : (p^(i+1)*q^(j+1))*r^(k+1) =
      10*r + (10*(((p*shortPlace (i+1)+(i+1))*shortPlace q+q)*shortPlace (j+1)+(j+1))*
        10^(d+1)+(k+1)) := by
    rw [short_correct (x:=i+1) (by omega) (by omega),
      short_correct hq.pos (by omega), short_correct (x:=j+1) (by omega) (by omega), hv] at eqn
    rw [eqn]
    ring
  have present := root_present (by positivity) eqr 20 (max (q+1) (10^d))
    (min (10^(d+1)-1) (if k=1 then 222222 else 999)) (max_le hqr rl) (le_min (by omega) rcap)
  have absent := use_below V hd
  exact Bool.noConfusion (absent.symm.trans present)

/-- All three-prime fixed points end in 1, and a repeated middle prime is bounded. -/
theorem three_prime_shape {p q r a₁ b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (hb : 0 < b) (hc : 0 < c)
    (h : a (p^a₁*q^b*r^c) = p^a₁*q^b*r^c) :
    c=1 ∧ (p^a₁*q^b*r^c)%10=1 ∧ (b=1 ∨ q≤222222) := by
  obtain rfl := largest_exponent_one hp hq hr hpq hqr ha hb hc h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have eqn := h.symm.trans (three_encoding i j 0 hp hq hr hpq hqr)
  obtain ⟨_,_,bq,_,_,hj,_⟩ := exponent_bounds (k:=0) hp hq hr hpq hqr h
  refine ⟨rfl,?_,?_⟩
  · rw [eqn]
    change (_*10+1)%10 = 1
    omega
  · by_cases h₀ : j=0
    · exact Or.inl (by omega)
    · right
      by_cases h₁ : j=1
      · simpa [h₁] using bq
      · have H := Nat.pow_le_pow_right hq.pos (show 2≤j by omega)
        by_contra! hbig
        have hb' := Nat.mul_le_mul hbig.le hbig.le
        nlinarith only [H,hb',bq,show j+1≤13 by omega]

/-- Exact arithmetic characterization for any prescribed three ordered primes and positive exponents. -/
theorem three_prime_iff {p q r a₁ b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (hb : 0 < b) (hc : 0 < c) :
    a (p^a₁*q^b*r^c) = p^a₁*q^b*r^c ↔
      c=1 ∧ (p^a₁*q^b-10)*r = 10*head p a₁ q b*place r+1 := by
  constructor
  · intro h
    obtain rfl := largest_exponent_one hp hq hr hpq hqr ha hb hc h
    exact ⟨rfl,(last_prime_iff hp hq hr hpq hqr ha hb).mp (by simpa only [pow_one] using h)⟩
  · rintro ⟨rfl,eqn⟩
    simpa only [pow_one] using (last_prime_iff hp hq hr hpq hqr ha hb).mpr eqn

end A067599Three

#print axioms A067599Three.largest_exponent_one
#print axioms A067599Three.three_prime_shape
#print axioms A067599Three.three_prime_iff
