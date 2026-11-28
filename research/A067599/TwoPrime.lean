import FormalConjectures.OEIS.«67599»

/-!
# Fixed points of OEIS A067599

The two-prime case reduces to two explicit primality questions.
The decimal encoding and prime factorization come from the pinned Formal Conjectures statement.
The seven-power-four family appears in the Left to Solve reduction by ArtemCherbaev (PR 1029).
-/

namespace A067599Study

open OeisA67599

private theorem digit_place_le {e : ℕ} (he : 0 < e) :
    10 ^ (Nat.digits 10 e).length ≤ 10 * e := by
  have hlen : 0 < (Nat.digits 10 e).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) e).2 (by simp; omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  have h := (Nat.lt_digits_length_iff (by decide : 1 < 10) e).1
    (show k < (Nat.digits 10 e).length by omega)
  rw [hk, pow_succ]
  omega

private theorem exponential_bound (k : ℕ) (hk : 7 ≤ k) : 11 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem no_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : a (p ^ k) ≠ p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hp2 := hp.two_le
  have hpow : 2 ≤ p ^ (j + 1) := le_trans hp2
    (by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega)))
  intro h
  rw [a, if_neg (Nat.not_lt.mpr hpow), hp.primeFactorsList_pow,
    List.replicate_dedup (Nat.succ_ne_zero j)] at h
  have eqn : p * 10 ^ (Nat.digits 10 (j+1)).length + (j+1) = p ^ (j+1) := by
    simpa [concatenateNats] using h
  have hdiv : p ∣ j+1 := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_right p _)).mp
    rw [eqn, pow_succ]
    exact Nat.dvd_mul_left p _
  have hsmall : j < 7 := by
    by_contra! hj
    have hplace := digit_place_le (show 0 < j+1 by omega)
    have hb : p * p^j ≤ p * (11*(j+1)) := by
      rw [← pow_succ', ← eqn]
      have hmul := Nat.mul_le_mul_left p hplace
      have hone := Nat.mul_le_mul_right (j+1) (show 1 ≤ p by omega)
      nlinarith
    have hpow' := Nat.le_of_mul_le_mul_left hb hp.pos
    have htwo := Nat.pow_le_pow_left hp2 j
    have hexp := exponential_bound j hj
    omega
  have hple := Nat.le_of_dvd (show 0 < j+1 by omega) hdiv
  have hlength : (Nat.digits 10 (j+1)).length = 1 := by
    have hhi := (Nat.digits_length_le_iff (k := 1) (by decide : 1 < 10) (j+1)).2
      (by simp; omega)
    have hlo := (Nat.lt_digits_length_iff (k := 0) (by decide : 1 < 10) (j+1)).2
      (by simp)
    omega
  rw [hlength, pow_one] at eqn
  interval_cases j <;> interval_cases p <;> norm_num at eqn

private theorem fold_lower (xs : List ℕ) (z : ℕ) :
    z * xs.prod ≤ (xs.flatMap (fun p => [p, 1])).foldl concatenateNats z := by
  induction xs generalizing z with
  | nil => simp
  | cons p xs ih =>
    have hd : p < 10 ^ (Nat.digits 10 p).length :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) p).1 (le_refl _)
    have hcat : z * p ≤ concatenateNats (concatenateNats z p) 1 := by
      have hm := Nat.mul_le_mul_left z hd.le
      change z*p ≤ (z * 10^(Nat.digits 10 p).length + p)*10+1
      omega
    calc
      z * (p :: xs).prod = (z * p) * xs.prod := by simp [Nat.mul_assoc]
      _ ≤ concatenateNats (concatenateNats z p) 1 * xs.prod :=
        Nat.mul_le_mul_right _ hcat
      _ ≤ _ := by simpa using ih (concatenateNats (concatenateNats z p) 1)

theorem squarefree_lt_encoding (n : ℕ) (hn : 2 ≤ n) (hs : Squarefree n) : n < a n := by
  have nd := hs.nodup_primeFactorsList
  have hmap : (n.primeFactorsList.flatMap fun p => [p, n.primeFactorsList.count p]) =
      n.primeFactorsList.flatMap (fun p => [p, 1]) := by
    apply List.flatMap_congr
    intro p hp
    simp [nd.count, hp]
  rw [a, if_neg (by omega), List.dedup_eq_self.mpr nd]
  dsimp only
  rw [hmap]
  have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  cases hlist : n.primeFactorsList with
  | nil => simp [hlist] at hprod; omega
  | cons p xs =>
    rw [hlist, List.prod_cons] at hprod
    have hpos : 0 < xs.prod := by
      by_contra! hz
      have : xs.prod = 0 := by omega
      simp [this] at hprod
      omega
    have hfirst : p < concatenateNats (concatenateNats 0 p) 1 := by
      change p < (0 * 10^(Nat.digits 10 p).length + p)*10+1
      omega
    calc
      n = p * xs.prod := hprod.symm
      _ < concatenateNats (concatenateNats 0 p) 1 * xs.prod :=
        Nat.mul_lt_mul_of_pos_right hfirst hpos
      _ ≤ _ := by simpa using fold_lower xs (concatenateNats (concatenateNats 0 p) 1)


private theorem factors_pair {p q : ℕ} (k : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p^k * q).primeFactorsList = List.replicate k p ++ [q] := by
  have h := Nat.perm_primeFactorsList_mul (pow_ne_zero k hp.ne_zero) hq.ne_zero
  rw [hp.primeFactorsList_pow, Nat.primeFactorsList_prime hq] at h
  have hs : (List.replicate k p ++ [q]).Pairwise (· ≤ ·) := by
    simp [List.pairwise_append, List.mem_replicate, hlt.le]
  exact h.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise hs

private theorem dedup_pair {p q : ℕ} (h : p ≠ q) (j : ℕ) :
    (List.replicate (j+1) p ++ [q]).dedup = [p,q] := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem]
    · exact ih
    · simp [List.mem_replicate]

theorem pair_encoding {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hk : 0 < k) :
    a (p^k*q) = (concatenateNats p k * 10^(Nat.digits 10 q).length + q)*10+1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hpos : 0 < p ^ j.succ := pow_pos hp.pos _
  have htwo : 2 ≤ p ^ j.succ * q := by
    exact le_trans hq.two_le (by simpa using Nat.mul_le_mul_right q hpos)
  rw [a, if_neg (Nat.not_lt.mpr htwo), factors_pair _ hp hq hlt, dedup_pair hlt.ne]
  simp [List.count_append, List.count_replicate, hlt.ne, Ne.symm hlt.ne, concatenateNats]

private def feasible (p k : ℕ) : Prop :=
  let m := p^k
  let c := concatenateNats p k
  p.Prime ∧ 10*c+10 < m ∧ m ≤ 100*c+10 ∧
    ∃ r : ZMod 30, (m : ZMod 30)*r = 10*c + 10*r + 1

private instance (p k : ℕ) : Decidable (feasible p k) := by unfold feasible; infer_instance

private theorem feasible_of_fixed {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hk : 0 < k) (h : a (p^k*q) = p^k*q) : feasible p k := by
  let c := concatenateNats p k
  let d := (Nat.digits 10 q).length
  have eqn : p^k*q = (c*10^d+q)*10+1 := h.symm.trans (pair_encoding hp hq hlt hk)
  have hlow : q < 10^d := (Nat.digits_length_le_iff (by decide : 1 < 10) q).1 (le_refl _)
  have hhigh : 10^d ≤ 10*q := digit_place_le hq.pos
  have hq2 := hq.two_le
  refine ⟨hp, ?_, ?_, (q : ZMod 30), ?_⟩
  · change 10*c+10 < p^k
    by_contra! hle
    have hm := Nat.mul_le_mul_right q hle
    have hc := Nat.mul_le_mul_left c hlow.le
    nlinarith
  · change p^k ≤ 100*c+10
    by_contra! hle
    have hm := Nat.mul_le_mul_right q (show 100*c+11 ≤ p^k by omega)
    have hc := Nat.mul_le_mul_left c hhigh
    nlinarith
  · have hid : ∀ e : ℕ, (10 : ZMod 30)^e*10=10 := by
      intro e
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, mul_assoc, show (10:ZMod 30)*10=10 by decide, ih]
    have hz := congrArg (fun x : ℕ => (x : ZMod 30)) eqn
    push_cast at hz ⊢
    change (p : ZMod 30)^k * q = 10*(c:ZMod 30)+10*q+1
    calc
      _ = ((c:ZMod 30)*10^d+q)*10+1 := hz
      _ = _ := by rw [add_mul, mul_assoc, hid]; ring

private theorem large_index_bound (j : ℕ) (hj : 15 ≤ j) : 1100*(j+1)+10 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

set_option maxHeartbeats 1200000 in
private theorem seven_cases {p k : ℕ} (hk : 0 < k) (hh : feasible p k) :
    (p=3 ∧ k=6) ∨ (p=3 ∧ k=7) ∨ (p=7 ∧ k=4) ∨
    (p=11 ∧ k=3) ∨ (p=17 ∧ k=3) ∨ (p=23 ∧ k=3) ∨ (p=29 ∧ k=3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨hp, lo, hi, r, hr⟩ := hh
  have hp2 := hp.two_le
  change 10*concatenateNats p (j+1)+10 < p^(j+1) at lo
  change p^(j+1) ≤ 100*concatenateNats p (j+1)+10 at hi
  have hc : concatenateNats p (j+1) ≤ 11*p*(j+1) := by
    have hm := Nat.mul_le_mul_left p (digit_place_le (show 0 < j+1 by omega))
    have he := Nat.mul_le_mul_right (j+1) (show 1 ≤ p by omega)
    unfold concatenateNats
    nlinarith
  have hjpow : p^j ≤ 1100*(j+1)+10 := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hp.pos
    rw [← pow_succ']
    nlinarith
  have hj : j < 15 := by
    by_contra! hj
    have := large_index_bound j hj
    have := Nat.pow_le_pow_left hp2 j
    omega
  rcases j with _ | j
  · change 10*(p*10+1)+10 < p^1 at lo
    simp at lo
    omega
  rcases j with _ | j
  · let φ := ZMod.castHom (show 3 ∣ 30 by decide) (ZMod 3)
    change ((p^2:ℕ):ZMod 30)*r = 10*((p*10+2:ℕ):ZMod 30)+10*r+1 at hr
    have hz := congrArg (fun x => φ x) hr
    push_cast at hz
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at hz
    have table : ∀ x y : ZMod 3, x^2*y = 10*(x*10+2)+10*y+1 → x=0 := by decide +kernel
    have hp0 := table (p:ZMod 3) (φ r) hz
    have hp3 := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp hp0)
    subst p
    exact False.elim ((show ¬ (10*concatenateNats 3 2+10 < 3^2) by decide +kernel) lo)
  · have hp3 : 3 ≤ (j+1+1)+1 := by omega
    have hsize : p < 130 := by
      by_contra! hb
      have h1 := Nat.mul_le_mul hb hb
      have h2 := Nat.mul_le_mul_right p h1
      have h3 := Nat.pow_le_pow_right hp.pos hp3
      have h4 : p^((j+1+1)+1) ≤ 16500*p+10 := by
        have hmul := Nat.mul_le_mul_left (11*p) (show (j+1+1)+1 ≤ 15 by omega)
        nlinarith
      nlinarith
    have reduce : ∀ p : Fin 130, ∀ k : Fin 16, 3 ≤ k.val → feasible p.val k.val →
        (p.val=3 ∧ k.val=6) ∨ (p.val=3 ∧ k.val=7) ∨ (p.val=7 ∧ k.val=4) ∨
        (p.val=11 ∧ k.val=3) ∨ (p.val=17 ∧ k.val=3) ∨ (p.val=23 ∧ k.val=3) ∨
        (p.val=29 ∧ k.val=3) := by decide +kernel
    exact reduce ⟨p,hsize⟩ ⟨_,by omega⟩ hp3 ⟨hp,lo,hi,r,hr⟩

private theorem modular_obstruction {m c q d D ell : ℕ}
    (hh : m*q = (c*10^d+q)*10+1)
    (hm : (m : ZMod D) = 10) (hper : (10 : ZMod D)^ell = 1)
    (hbad : (-(10*(c : ZMod D)))^ell ≠ 1) : False := by
  have hz := congrArg (fun x : ℕ => (x : ZMod D)) hh
  push_cast at hz
  rw [hm] at hz
  have hu : (-(10*(c : ZMod D)))*(10:ZMod D)^d = 1 := by linear_combination hz
  have hv := congrArg (fun x : ZMod D => x^ell) hu
  change ((-(10*(c : ZMod D)))*(10:ZMod D)^d)^ell = (1:ZMod D)^ell at hv
  rw [mul_pow, ← pow_mul, Nat.mul_comm d ell, pow_mul, hper, one_pow, mul_one, one_pow] at hv
  exact hbad hv

set_option maxRecDepth 50000 in
/-- When the larger prime occurs once, only the two listed prime powers can precede it. -/
theorem two_prime_prefix {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hk : 0 < k) (h : a (p^k*q) = p^k*q) : (p=3 ∧ k=7) ∨ (p=7 ∧ k=4) := by
  have possible := seven_cases hk (feasible_of_fixed hp hq hlt hk h)
  have eqn := h.symm.trans (pair_encoding hp hq hlt hk)
  rcases possible with ⟨rfl,rfl⟩ | h3 | h7 | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim (modular_obstruction (D:=719) (ell:=359) eqn (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  · exact Or.inl h3
  · exact Or.inr h7
  · exact False.elim (modular_obstruction (D:=1321) (ell:=55) eqn (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  · exact False.elim (modular_obstruction (D:=4903) (ell:=1634) eqn (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  · exact False.elim (modular_obstruction (D:=12157) (ell:=2026) eqn (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  · exact False.elim (modular_obstruction (D:=24379) (ell:=8126) eqn (by decide +kernel)
      (by decide +kernel) (by decide +kernel))

private theorem repeated_encoding {p q : ℕ} (i j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) :
    a (p^(i+1)*q^(j+1)) =
      (concatenateNats p (i+1) * 10^(Nat.digits 10 q).length + q) *
        10^(Nat.digits 10 (j+1)).length + (j+1) := by
  let lp := List.replicate (i+1) p
  let lq := List.replicate (j+1) q
  have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero (i+1) hp.ne_zero)
    (pow_ne_zero (j+1) hq.ne_zero)
  rw [hp.primeFactorsList_pow, hq.primeFactorsList_pow] at hperm
  have hs : (lp ++ lq).Pairwise (· ≤ ·) := by
    simp [lp, lq, List.pairwise_append, List.mem_replicate, hlt.le]
  have hlist : (p^(i+1)*q^(j+1)).primeFactorsList = lp ++ lq :=
    hperm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise hs
  have hnot : p ∉ lq := by simp [lq, List.mem_replicate, hlt.ne]
  have hdup : (lp ++ lq).dedup = [p,q] := by
    unfold lp
    clear hlist hs hperm lp
    induction i with
    | zero =>
      rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_notMem]
      · simp [lq, List.replicate_dedup]
      · simpa using hnot
    | succ i ih =>
      rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem]
      · exact ih
      · simp [List.mem_replicate]
  have hpp : 1 ≤ p^(i+1) := pow_pos hp.pos _
  have hqq : 2 ≤ q^(j+1) := le_trans hq.two_le
    (by simpa using (Nat.pow_le_pow_right hq.pos (show 1 ≤ j+1 by omega)))
  have htwo : 2 ≤ p^(i+1)*q^(j+1) := le_trans hqq
    (by simpa using Nat.mul_le_mul_right (q^(j+1)) hpp)
  rw [a, if_neg (Nat.not_lt.mpr htwo), hlist, hdup]
  simp [lp, lq, List.count_append, List.count_replicate, hlt.ne, Ne.symm hlt.ne, concatenateNats]

private theorem exponents_bound {p q i j : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p^(i+1)*q^(j+1) =
      (concatenateNats p (i+1) * 10^(Nat.digits 10 q).length + q) *
        10^(Nat.digits 10 (j+1)).length + (j+1)) :
    p^i*q^j ≤ 1111*(i+1)*(j+1) := by
  have ha : concatenateNats p (i+1) ≤ 11*p*(i+1) := by
    have ha₀ := Nat.mul_le_mul_left p (digit_place_le (show 0 < i+1 by omega))
    have ha₁ := Nat.mul_le_mul_right (i+1) (show 1 ≤ p by omega)
    unfold concatenateNats
    nlinarith only [ha₀,ha₁]
  have hb₀ := Nat.mul_le_mul ha (digit_place_le (show 0 < q by omega))
  have hb₁ := Nat.mul_le_mul_right q (show 1 ≤ p*(i+1) from Nat.succ_le_of_lt (by positivity))
  have hb : concatenateNats p (i+1)*10^(Nat.digits 10 q).length+q ≤ 111*p*(i+1)*q := by
    nlinarith only [hb₀,hb₁]
  have hc₀ := Nat.mul_le_mul hb (digit_place_le (show 0 < j+1 by omega))
  have hc₁ := Nat.mul_le_mul_right (j+1) (show 1 ≤ p*q*(i+1) from Nat.succ_le_of_lt (by positivity))
  apply Nat.le_of_mul_le_mul_left (c:=p*q) _ (by positivity)
  rw [pow_succ p i, pow_succ q j] at h
  nlinarith only [h,hc₀,hc₁]

private theorem exp_separation_two (i : ℕ) (hi : 15 ≤ i) : 1111*(i+1) < 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

private theorem exp_separation_three (j : ℕ) (hj : 9 ≤ j) : 1111*(j+1) < 3^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private def shortPlace (n : ℕ) : ℕ :=
  if n<10 then 10 else if n<100 then 100 else if n<1000 then 1000 else 10000

private theorem shortPlace_correct {n : ℕ} (hn : 0 < n) (hu : n < 10000) :
    10^(Nat.digits 10 n).length = shortPlace n := by
  have width {w : ℕ} (lo : 10^w ≤ n) (hi : n < 10^(w+1)) :
      (Nat.digits 10 n).length = w+1 := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 lo
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hi
    omega
  unfold shortPlace
  split_ifs with h₁ h₂ h₃
  · rw [width (w:=0) (by simp; omega) (by simpa using h₁)]; decide
  · rw [width (w:=1) (by simp; omega) (by norm_num; omega)]; decide
  · rw [width (w:=2) (by norm_num; omega) (by norm_num; omega)]; decide
  · rw [width (w:=3) (by norm_num; omega) (by norm_num; omega)]; decide

private def rawEquation (p q i j : ℕ) : Prop :=
  p^(i+1)*q^(j+1) = ((p*shortPlace (i+1)+(i+1))*shortPlace q+q)*10+(j+1)

private instance (p q i j : ℕ) : Decidable (rawEquation p q i j) := by
  unfold rawEquation; infer_instance

private def below (bound : ℕ) (f : ℕ → Bool) := (List.range bound).all f

private theorem below_use {bound i : ℕ} {f : ℕ → Bool} (h : below bound f = true)
    (hi : i < bound) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem square_tail_check :
    below 15 (fun i => below (1 + 2222*(i+1) / 2^i) (fun q =>
      decide (2 < q → q ≠ 9 → ¬ rawEquation 2 q i 1))) = true := by decide +kernel

private theorem higher_tail_check :
    below 100 (fun p => decide (p.Prime) == false || below 15 (fun i => below 9 (fun j =>
      decide (2 ≤ j ∧ p^i*(p+1)^j ≤ 1111*(i+1)*(j+1)) == false ||
        below 100 (fun q => decide (p < q → ¬ rawEquation p q i j))))) = true := by decide +kernel

/-- With two distinct primes, the larger prime cannot occur twice or more in a fixed point. -/
theorem no_repeated_larger {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hjpos : 0 < j) : a (p^(i+1)*q^(j+1)) ≠ p^(i+1)*q^(j+1) := by
  intro h
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have eqn := h.symm.trans (repeated_encoding i j hp hq hlt)
  have full := exponents_bound hp.two_le hq.two_le eqn
  have hpi : i+1 ≤ p^i := le_trans (Nat.succ_le_of_lt (show i < 2^i from Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hp.two_le i)
  have hqj : j+1 ≤ q^j := le_trans (Nat.succ_le_of_lt (show j < 2^j from Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hq.two_le j)
  have boundi : p^i ≤ 1111*(i+1) := by
    have hmul := Nat.mul_le_mul_left (p^i) hqj
    apply Nat.le_of_mul_le_mul_left (c:=j+1) _ (by omega)
    nlinarith only [hmul,full]
  have boundj : q^j ≤ 1111*(j+1) := by
    have hmul := Nat.mul_le_mul_right (q^j) hpi
    apply Nat.le_of_mul_le_mul_left (c:=i+1) _ (by omega)
    nlinarith only [hmul,full]
  have hi : i < 15 := by
    by_contra! hbig
    have := exp_separation_two i hbig
    have := Nat.pow_le_pow_left hp.two_le i
    omega
  have hj : j < 9 := by
    by_contra! hbig
    have := exp_separation_three j hbig
    have := Nat.pow_le_pow_left hq3 j
    omega
  have hqsmall : q < 10000 := by
    have := Nat.pow_le_pow_right hq.pos (show 1 ≤ j by omega)
    simp only [pow_one] at this
    omega
  have raw : rawEquation p q i j := by
    unfold rawEquation
    unfold concatenateNats at eqn
    rw [shortPlace_correct (by omega : 0 < i+1) (by omega),
      shortPlace_correct hq.pos hqsmall,
      shortPlace_correct (by omega : 0 < j+1) (by omega)] at eqn
    simpa only [shortPlace, if_pos (show j+1 < 10 by omega)] using eqn
  by_cases hone : j=1
  · subst j
    have heven : 2 ∣ p^(i+1)*q^2 := by
      rw [eqn]
      change 2 ∣ _ * 10 + 2
      omega
    have hpeq : p=2 := by
      rcases Nat.prime_two.dvd_mul.mp heven with ha | hb
      · exact ((Nat.dvd_prime_two_le hp (by decide)).mp (Nat.prime_two.dvd_of_dvd_pow ha)).symm
      · have := (Nat.dvd_prime_two_le hq (by decide)).mp (Nat.prime_two.dvd_of_dvd_pow hb)
        omega
    subst p
    have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
    have hb : q < 1 + 2222*(i+1)/2^i := by
      have hm : q * 2^i ≤ 2222*(i+1) := by
        simp only [pow_one] at full
        nlinarith only [full]
      have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).2 hm
      omega
    have hfin := below_use (below_use square_tail_check hi) hb
    exact (of_decide_eq_true hfin) hlt hq9 raw
  · have hj2 : 2 ≤ j := by omega
    have hq100 : q < 100 := by
      by_contra! hb
      have hm := Nat.mul_le_mul hb hb
      have := Nat.pow_le_pow_right hq.pos hj2
      nlinarith
    have hfeas : p^i*(p+1)^j ≤ 1111*(i+1)*(j+1) :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt j)) full
    have hpcheck := below_use higher_tail_check (show p<100 by omega)
    simp only [decide_eq_true hp] at hpcheck
    have hjcheck := below_use (below_use hpcheck hi) hj
    have ok : decide (2 ≤ j ∧ p^i*(p+1)^j ≤ 1111*(i+1)*(j+1)) = true :=
      decide_eq_true ⟨hj2,hfeas⟩
    simp only [ok] at hjcheck
    exact (of_decide_eq_true (below_use hjcheck hq100)) hlt raw

theorem two_prime_fixed_point {p q k e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hk : 0 < k) (he : 0 < e)
    (h : a (p^k*q^e) = p^k*q^e) : e=1 ∧ ((p=3 ∧ k=7) ∨ (p=7 ∧ k=4)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  cases j with
  | zero => exact ⟨rfl, two_prime_prefix hp hq hlt (by omega) (by simpa using h)⟩
  | succ j => exact False.elim (no_repeated_larger hp hq hlt (Nat.succ_pos j) h)

/-- Candidate last prime, using a zero-based decimal exponent s and a period L. -/
private def familyQ (c D s L t : ℕ) : ℕ := (100*c*10^(s+L*t)+1)/D

def threeQ (t : ℕ) : ℕ := familyQ 37 2177 665 930 t
def sevenQ (t : ℕ) : ℕ := familyQ 74 2391 135 199 t

private theorem decimal_period {D L d : ℕ} (hper : (10:ℕ)^L ≡ 1 [MOD D]) :
    (10:ℕ)^d ≡ 10^(d%L) [MOD D] := calc
  _ ≡ 10^(d%L)*(10^L)^(d/L) [MOD D] := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  _ ≡ _ [MOD D] := by
    simpa only [one_pow, mul_one] using
      (Nat.ModEq.refl ((10:ℕ)^(d%L))).mul (hper.pow (d/L))

private theorem family_member {p k c D s L : ℕ} (t : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hm : p^k = D+10) (hc : concatenateNats p k = c) (hp0 : p < 10^s)
    (hhi : 10*c < D) (hlo : D ≤ 100*c)
    (hper : (10:ℕ)^L ≡ 1 [MOD D]) (hbase : 100*c*10^s+1 ≡ 0 [MOD D])
    (hprime : (familyQ c D s L t).Prime) :
    p < familyQ c D s L t ∧ a (p^k*familyQ c D s L t) = p^k*familyQ c D s L t := by
  let v := s+L*t
  let b := 10^v
  let q := familyQ c D s L t
  have hbmod : b ≡ 10^s [MOD D] := by
    change (10:ℕ)^(s+L*t) ≡ 10^s [MOD D]
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (Nat.ModEq.refl ((10:ℕ)^s)).mul (hper.pow t)
  have hz : 100*c*b+1 ≡ 0 [MOD D] :=
    (((Nat.ModEq.refl (100*c)).mul hbmod).add (Nat.ModEq.refl 1)).trans hbase
  have hz' : (100*c*b+1)%D=0 := by simpa [Nat.ModEq] using hz
  have hmul : D*q = 100*c*b+1 := by
    have hd := Nat.mod_add_div (100*c*b+1) D
    change D*((100*c*b+1)/D) = 100*c*b+1
    omega
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hpbelow : p < b := lt_of_lt_of_le hp0
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show s ≤ v by dsimp [v]; omega))
  have hqb : b ≤ q := by
    by_contra! hx
    have x := Nat.mul_le_mul_left D hx.le
    have y := Nat.mul_le_mul_right b hlo
    nlinarith only [hmul,x,y]
  have hqtop : q < b*10 := by
    by_contra! hx
    have x := Nat.mul_le_mul (show 10*c+1 ≤ D by omega) hx
    nlinarith only [x,hmul,hbpos]
  have hwidth : (Nat.digits 10 q).length = v+1 := by
    have x := (Nat.lt_digits_length_iff (by decide : 1<10) q).2 hqb
    have y := (Nat.digits_length_le_iff (by decide : 1<10) q).2
      (show q < 10^(v+1) by rw [pow_succ]; exact hqtop)
    omega
  have hpq := lt_of_lt_of_le hpbelow hqb
  change p < q ∧ a (p^k*q) = p^k*q
  refine ⟨hpq, ?_⟩
  rw [pair_encoding hp hprime hpq hk, hc, hwidth, pow_succ, hm]
  change (c*(b*10)+q)*10+1 = (D+10)*q
  nlinarith only [hmul]

private theorem three_member (t : ℕ) (h : (threeQ t).Prime) :
    3 < threeQ t ∧ a (3^7*threeQ t) = 3^7*threeQ t :=
  family_member (c:=37) (D:=2177) (s:=665) (L:=930) t (by decide : Nat.Prime 3) (by decide : 0 < 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

private theorem seven_member (t : ℕ) (h : (sevenQ t).Prime) :
    7 < sevenQ t ∧ a (7^4*sevenQ t) = 7^4*sevenQ t :=
  family_member (c:=74) (D:=2391) (s:=135) (L:=199) t (by decide : Nat.Prime 7) (by decide : 0 < 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

private theorem recover_member {m c D s L q d : ℕ}
    (heq : m*q = (c*10^d+q)*10+1) (hm : m=D+10) (hD : 0<D) (hL : 0<L)
    (hper : (10:ℕ)^L ≡ 1 [MOD D])
    (table : below L (fun r => decide ((10*c*10^r+1)%D = 0 → r = s+1)) = true) :
    q = familyQ c D s L (d/L) := by
  rw [hm] at heq
  have hprod : D*q=10*c*10^d+1 := by nlinarith only [heq]
  have hz : 10*c*10^d+1 ≡ 0 [MOD D] := by
    rw [← hprod]
    simp [Nat.ModEq]
  have hf := ((Nat.ModEq.refl (10*c)).mul (decimal_period (d:=d) hper)).add (Nat.ModEq.refl 1)
  have hr : (10*c*10^(d%L)+1)%D = 0 := by simpa [Nat.ModEq] using hf.symm.trans hz
  have hres := (of_decide_eq_true (below_use table (Nat.mod_lt d hL))) hr
  have hd : d=(s+L*(d/L))+1 := by have := Nat.mod_add_div d L; omega
  rw [hd, pow_succ] at hprod
  have hnum : 100*c*10^(s+L*(d/L))+1 = D*q := by nlinarith only [hprod]
  unfold familyQ
  rw [hnum, Nat.mul_div_cancel_left _ hD]

private theorem three_table :
    below 930 (fun r => decide ((10*37*10^r+1)%2177=0 → r=665+1)) = true := by decide +kernel

private theorem seven_table :
    below 199 (fun r => decide ((10*74*10^r+1)%2391=0 → r=135+1)) = true := by decide +kernel

/-- Existence with exactly two distinct primes is equivalent to primality in these two sequences. -/
theorem two_prime_iff :
    (∃ p q k e : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ 0<k ∧ 0<e ∧ a (p^k*q^e) = p^k*q^e) ↔
      (∃ t : ℕ, (threeQ t).Prime) ∨ (∃ t : ℕ, (sevenQ t).Prime) := by
  constructor
  · rintro ⟨p,q,k,e,hp,hq,hlt,hk,he,hh⟩
    obtain ⟨rfl, cases'⟩ := two_prime_fixed_point hp hq hlt hk he hh
    rw [pow_one] at hh
    have eqn := hh.symm.trans (pair_encoding hp hq hlt hk)
    rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hq' := recover_member (c:=37) (D:=2177) (s:=665) (L:=930) eqn
        (by decide +kernel) (by decide) (by decide) (by decide +kernel) three_table
      exact Or.inl ⟨_, hq' ▸ hq⟩
    · have hq' := recover_member (c:=74) (D:=2391) (s:=135) (L:=199) eqn
        (by decide +kernel) (by decide) (by decide) (by decide +kernel) seven_table
      exact Or.inr ⟨_, hq' ▸ hq⟩
  · rintro (⟨t,h⟩ | ⟨t,h⟩)
    · obtain ⟨hlt,hf⟩ := three_member t h
      exact ⟨3,threeQ t,7,1,by decide,h,hlt,by decide,by decide,by simpa only [pow_one] using hf⟩
    · obtain ⟨hlt,hf⟩ := seven_member t h
      exact ⟨7,sevenQ t,4,1,by decide,h,hlt,by decide,by decide,by simpa only [pow_one] using hf⟩

/-- A prime in either sequence gives a witness for the original existence question. -/
theorem solution_of_family_prime
    (h : (∃ t : ℕ, (threeQ t).Prime) ∨ (∃ t : ℕ, (sevenQ t).Prime)) :
    ∃ n : ℕ, 2 ≤ n ∧ a n = n := by
  obtain ⟨p,q,k,e,hp,hq,_,hk,_,hf⟩ := two_prime_iff.mpr h
  have hp2 := le_trans hp.two_le
    (by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)))
  refine ⟨p^k*q^e, ?_, hf⟩
  have qpos := hq.pos
  exact le_trans hp2 (Nat.le_mul_of_pos_right _ (pow_pos qpos _))

private theorem composite_of_fermat (n : ℕ) (hn : 1 < n) (hc : Nat.Coprime 2 n)
    (fail : 2^(n-1)%n ≠ 1) : ¬ n.Prime := by
  intro hp
  have h := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h
  change 2^(n-1)%n = 1%n at h
  exact fail (h.trans (Nat.mod_eq_of_lt hn))

private def residue (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let r := residue m b fuel (e/2)
    let square := r*r % m
    if e%2=0 then square else square*b%m

private theorem residue_spec (m b fuel e : ℕ) (bound : e < 2^fuel) :
    residue m b fuel e ≡ b^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he : e=0 := by simpa using bound
    subst e
    simpa only [residue, pow_zero] using Nat.mod_modEq 1 m
  | succ k ih =>
    rw [pow_succ] at bound
    have h := ih (e/2) (by omega)
    let r := residue m b k (e/2)
    have hs : r*r%m ≡ b^(e/2)*b^(e/2) [MOD m] := (Nat.mod_modEq _ _).trans (h.mul h)
    have bits := Nat.mod_add_div e 2
    simp only [residue]
    split_ifs with hbit
    · simpa only [← pow_add, show e/2+e/2=e by omega] using hs
    · have hx := (Nat.mod_modEq (r*r%m*b) m).trans (hs.mul (Nat.ModEq.refl b))
      have hex : (e/2+e/2)+1 = e := by omega
      simpa only [←pow_add, ←pow_succ, hex] using hx

private theorem fails_fermat (n fuel : ℕ) (hn : 1<n) (cop : Nat.Coprime 2 n)
    (size : n-1 < 2^fuel) (different : residue n 2 fuel (n-1) % n ≠ 1) : ¬n.Prime := by
  apply composite_of_fermat n hn cop
  have h := residue_spec n 2 fuel (n-1) size
  change residue n 2 fuel (n-1) % n = 2^(n-1)%n at h
  exact fun top => different (h.trans top)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem small_three {t : ℕ} (ht : t < 2) : ¬ (threeQ t).Prime := by
  interval_cases t
  · exact fails_fermat _ 2500 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m:=17) (by decide +kernel) (by decide) (by decide +kernel)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem small_seven {t : ℕ} (ht : t < 6) : ¬ (sevenQ t).Prime := by
  interval_cases t
  · exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m:=1550449) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m:=13) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fails_fermat _ 2500 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m:=631) (by decide +kernel) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m:=15403) (by decide +kernel) (by decide) (by decide +kernel)

/-- A two-prime fixed point would exceed 10^1000. -/
theorem two_prime_large {p q k e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hk : 0 < k) (he : 0 < e) (hh : a (p^k*q^e) = p^k*q^e) :
    10^1000 < p^k*q^e := by
  obtain ⟨rfl,hcases⟩ := two_prime_fixed_point hp hq hlt hk he hh
  rw [pow_one] at hh ⊢
  by_contra! hn
  have hp2 : 2 ≤ p^k := le_trans hp.two_le
    (by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)))
  have hqsmaller : q < p^k*q := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < p^k by omega) hq.pos
  have hd := (Nat.digits_length_le_iff (k:=1000) (by decide : 1 < 10) q).2 (lt_of_lt_of_le hqsmaller hn)
  have eqn := hh.symm.trans (pair_encoding hp hq hlt hk)
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hq' := recover_member (c:=37) (D:=2177) (s:=665) (L:=930) eqn
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) three_table
    exact (small_three (t:=(Nat.digits 10 q).length/930) (by omega)) ((congrArg Nat.Prime hq').mp hq)
  · have hq' := recover_member (c:=74) (D:=2391) (s:=135) (L:=199) eqn
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) seven_table
    exact (small_seven (t:=(Nat.digits 10 q).length/199) (by omega)) ((congrArg Nat.Prime hq').mp hq)


end A067599Study
#print axioms A067599Study.no_prime_power
#print axioms A067599Study.squarefree_lt_encoding
#print axioms A067599Study.two_prime_fixed_point
#print axioms A067599Study.two_prime_iff
#print axioms A067599Study.solution_of_family_prime
#print axioms A067599Study.two_prime_large
