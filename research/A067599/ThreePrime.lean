import FormalConjectures.OEIS.«67599»

/-!
# Three distinct prime factors in OEIS A067599

All statements use the decimal encoding in the original problem.
-/

namespace A067599Three

open OeisA67599

/-- The place value by which a decimal block shifts the preceding digits. -/
def place (x : ℕ) : ℕ := 10 ^ (Nat.digits 10 x).length

private theorem place_le {x : ℕ} (hx : 0 < x) : place x ≤ 10*x := by
  have hh : 0 < (Nat.digits 10 x).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 (by simp; omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).1
    (show k < (Nat.digits 10 x).length by omega)
  simp only [place, hk, pow_succ]
  omega

private theorem lt_place (x : ℕ) : x < place x :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

private theorem dedup_run {p : ℕ} {xs : List ℕ} (i : ℕ) (h : p ∉ xs) :
    (List.replicate (i+1) p ++ xs).dedup = p :: xs.dedup := by
  induction i with
  | zero => simp [List.dedup_cons_of_notMem h]
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem]
    · exact ih
    · simp [List.mem_replicate]

/-- The original encoding on three ordered distinct primes. -/
theorem three_encoding {p q r : ℕ} (i j k : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    a (p^(i+1)*q^(j+1)*r^(k+1)) =
      (((((p*place (i+1)+(i+1))*place q+q)*place (j+1)+(j+1))*place r+r)*
        place (k+1)+(k+1)) := by
  let lp := List.replicate (i+1) p
  let lq := List.replicate (j+1) q
  let lr := List.replicate (k+1) r
  have hpr := hpq.trans hqr
  have h1 := Nat.perm_primeFactorsList_mul (pow_ne_zero (i+1) hp.ne_zero)
    (pow_ne_zero (j+1) hq.ne_zero)
  have h2 := Nat.perm_primeFactorsList_mul
    (Nat.mul_ne_zero (pow_ne_zero (i+1) hp.ne_zero) (pow_ne_zero (j+1) hq.ne_zero))
    (pow_ne_zero (k+1) hr.ne_zero)
  rw [hp.primeFactorsList_pow, hq.primeFactorsList_pow] at h1
  rw [hr.primeFactorsList_pow] at h2
  have hperm := h2.trans (h1.append_right lr)
  have hs : ((lp ++ lq) ++ lr).Pairwise (· ≤ ·) := by
    simp [lp, lq, lr, List.pairwise_append, List.mem_replicate, hpq.le, hqr.le, hpr.le]
  have hlist : (p^(i+1)*q^(j+1)*r^(k+1)).primeFactorsList = (lp ++ lq) ++ lr :=
    hperm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise hs
  have hnp : p ∉ lq ++ lr := by simp [lq, lr, List.mem_replicate, hpq.ne, hpr.ne]
  have hnq : q ∉ lr := by simp [lr, List.mem_replicate, hqr.ne]
  have hd : ((lp ++ lq) ++ lr).dedup = [p,q,r] := by
    rw [List.append_assoc, dedup_run i hnp, dedup_run j hnq]
    simp [lr, List.replicate_dedup]
  have hn : 2 ≤ p^(i+1)*q^(j+1)*r^(k+1) := by
    have hb : 2 ≤ r^(k+1) := le_trans hr.two_le
      (by simpa using (Nat.pow_le_pow_right hr.pos (show 1 ≤ k+1 by omega)))
    have hpos : 1 ≤ p^(i+1)*q^(j+1) := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    exact hb.trans (by simpa using Nat.mul_le_mul_right (r^(k+1)) hpos)
  rw [a, if_neg (Nat.not_lt.mpr hn), hlist, hd]
  simp [lp, lq, lr, List.count_append, List.count_replicate, hpq.ne, hqr.ne, hpr.ne,
    Ne.symm hpq.ne, Ne.symm hqr.ne, Ne.symm hpr.ne, concatenateNats, place]

private theorem append_bound {z K v x : ℕ} (hz : z ≤ K*v) (hv : 0 < v) (hx : 0 < x) :
    z*place x+x ≤ (10*K+1)*(v*x) := by
  have h₁ := Nat.mul_le_mul hz (place_le hx)
  have h₂ := Nat.mul_le_mul_right x hv
  nlinarith only [h₁,h₂]

private theorem growth {p q r i j k : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p^(i+1)*q^(j+1)*r^(k+1) =
      (((((p*place (i+1)+(i+1))*place q+q)*place (j+1)+(j+1))*place r+r)*
        place (k+1)+(k+1))) :
    p^i*q^j*r^k ≤ 111111*(i+1)*(j+1)*(k+1) := by
  have h₁ := append_bound (show p ≤ 1*p by simp) hp (Nat.succ_pos i)
  have h₂ := append_bound h₁ (by positivity) hq
  have h₃ := append_bound h₂ (by positivity) (Nat.succ_pos j)
  have h₄ := append_bound h₃ (by positivity) hr
  have h₅ := append_bound h₄ (by positivity) (Nat.succ_pos k)
  apply Nat.le_of_mul_le_mul_left (c:=p*q*r) _ (by positivity)
  rw [pow_succ p i, pow_succ q j, pow_succ r k] at h
  nlinarith only [h,h₅]

private theorem smaller_factors {x y z u v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hy : v ≤ y) (hz : w ≤ z) (h : x*y*z ≤ u*v*w) : x ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hv hw)
  calc x*(v*w) ≤ x*(y*z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hz)
       _ ≤ u*(v*w) := by simpa [Nat.mul_assoc] using h

private theorem index_le_pow {s : ℕ} (h : 2 ≤ s) (i : ℕ) : i+1 ≤ s^i :=
  le_trans (Nat.succ_le_of_lt (show i < 2^i from Nat.lt_two_pow_self)) (Nat.pow_le_pow_left h i)

private theorem cutoff_two (i : ℕ) (hi : 22 ≤ i) : 111111*(i+1) < 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

private theorem cutoff_three (j : ℕ) (hj : 13 ≤ j) : 111111*(j+1) < 3^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private theorem cutoff_five (k : ℕ) (hk : 9 ≤ k) : 111111*(k+1) < 5^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem r_five {p q r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : 5 ≤ r := by
  have := hp.two_le
  have h4 : r ≠ 4 := by rintro rfl; norm_num at hr
  omega

/-- Uniform growth and exponent bounds for a three-prime fixed point. -/
theorem exponent_bounds {p q r i j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (h : a (p^(i+1)*q^(j+1)*r^(k+1)) = p^(i+1)*q^(j+1)*r^(k+1)) :
    p^i*q^j*r^k ≤ 111111*(i+1)*(j+1)*(k+1) ∧
    p^i ≤ 111111*(i+1) ∧ q^j ≤ 111111*(j+1) ∧ r^k ≤ 111111*(k+1) ∧
    i < 22 ∧ j < 13 ∧ k < 9 := by
  have H := growth hp.pos hq.pos hr.pos (h.symm.trans (three_encoding i j k hp hq hr hpq hqr))
  have P := index_le_pow hp.two_le i
  have Q := index_le_pow hq.two_le j
  have R := index_le_pow hr.two_le k
  have Bp := smaller_factors (Nat.succ_pos j) (Nat.succ_pos k) Q R H
  have Bq := smaller_factors (x:=q^j) (u:=111111*(j+1))
    (Nat.succ_pos i) (Nat.succ_pos k) P R (by simpa [mul_assoc,mul_comm,mul_left_comm] using H)
  have Br := smaller_factors (x:=r^k) (u:=111111*(k+1))
    (Nat.succ_pos i) (Nat.succ_pos j) P Q (by simpa [mul_assoc,mul_comm,mul_left_comm] using H)
  refine ⟨H,Bp,Bq,Br,?_,?_,?_⟩
  · by_contra! hi
    have := cutoff_two i hi
    have := Nat.pow_le_pow_left hp.two_le i
    omega
  · by_contra! hj
    have := cutoff_three j hj
    have := Nat.pow_le_pow_left (show 3 ≤ q by have := hp.two_le; omega) j
    omega
  · by_contra! hk
    have := cutoff_five k hk
    have := Nat.pow_le_pow_left (r_five hp hr hpq hqr) k
    omega

/-- Decimal prefix formed by the first two prime/exponent pairs. -/
def head (p a q b : ℕ) : ℕ := ((p*place a+a)*place q+q)*place b+b

/-- If the last exponent is one, its prime is recovered from its decimal length. -/
theorem last_prime_iff {p q r a₁ b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (hb : 0 < b) :
    a (p^a₁*q^b*r) = p^a₁*q^b*r ↔
      (p^a₁*q^b-10)*r = 10*head p a₁ q b*place r+1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have H := three_encoding i j 0 hp hq hr hpq hqr
  change a (p^(i+1)*q^(j+1)*r^1) = (head p (i+1) q (j+1)*place r+r)*10+1 at H
  rw [pow_one] at H
  rw [H]
  set M := p^(i+1)*q^(j+1)
  set C := head p (i+1) q (j+1)
  constructor
  · intro eq
    have hm : 10 ≤ M := by
      by_contra! hs
      have ht := Nat.mul_le_mul_right r hs.le
      nlinarith only [ht,eq]
    have hsplit := congrArg (· * r) (Nat.sub_add_cancel hm)
    nlinarith only [eq,hsplit]
  · intro eq
    have hm : 10 ≤ M := by
      by_contra! hs
      simp [Nat.sub_eq_zero_of_le hs.le] at eq
    have hsplit := Nat.sub_add_cancel hm
    nlinarith only [eq, congrArg (· * r) hsplit]

/-- Numerical window for the first two prime powers; valid at every digit length. -/
theorem prefix_window {p q r a₁ b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (hb : 0 < b)
    (h : a (p^a₁*q^b*r) = p^a₁*q^b*r) :
    10*head p a₁ q b+10 < p^a₁*q^b ∧ p^a₁*q^b ≤ 100*head p a₁ q b+10 := by
  have eq := (last_prime_iff hp hq hr hpq hqr ha hb).mp h
  set M := p^a₁*q^b
  set C := head p a₁ q b
  have hm : 10 ≤ M := by
    by_contra! hs
    simp [Nat.sub_eq_zero_of_le hs.le] at eq
  have eq' : M*r = 10*C*place r+10*r+1 := by
    have hh := congrArg (· * r) (Nat.sub_add_cancel hm)
    nlinarith only [eq,hh]
  constructor
  · by_contra! ht
    have H := Nat.mul_le_mul_right r ht
    have H' := Nat.mul_le_mul_left (10*C) (lt_place r).le
    nlinarith only [eq',H,H']
  · by_contra! ht
    have H := Nat.mul_le_mul_right r (show 100*C+11 ≤ M by omega)
    have H' := Nat.mul_le_mul_left (10*C) (place_le hr.pos)
    have hr' := hr.two_le
    nlinarith only [eq',H,H',hr']

/-- Divisor equation for the branch with both larger primes occurring once. -/
theorem bilinear_identity {p q r a₁ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a₁) (h : a (p^a₁*q*r) = p^a₁*q*r) :
    ((p^a₁ : ℤ)*q-10)*((p^a₁ : ℤ)*r-100*(place r : ℤ)) =
    (p^a₁ : ℤ)*((10*((p*place a₁+a₁)*place q : ℕ)+1)*(10*(place r : ℤ))+1) +
      1000*(place r : ℤ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  have H := three_encoding i 0 0 hp hq hr hpq hqr
  change a (p^(i+1)*q^1*r^1) =
    ((((p*place (i+1)+(i+1))*place q+q)*10+1)*place r+r)*10+1 at H
  simp only [pow_one] at H
  rw [h] at H
  have H' := congrArg (Nat.cast (R:=ℤ)) H
  push_cast at H' ⊢
  linear_combination (p:ℤ)^i.succ * H'

end A067599Three

#print axioms A067599Three.exponent_bounds
#print axioms A067599Three.last_prime_iff
#print axioms A067599Three.prefix_window
#print axioms A067599Three.bilinear_identity
