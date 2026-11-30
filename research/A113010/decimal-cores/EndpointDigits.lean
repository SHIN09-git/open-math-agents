import FixedPointGaps

/-! Digital-sum tests for the two endpoints in the A113010 length gaps. -/
namespace A113010Gap

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- Splitting at any decimal position preserves the sum of the two digit sums. -/
theorem digitSum_split (n k : ℕ) :
    digitSum (n % 10^k) + digitSum (n / 10^k) = digitSum n := by
  unfold digitSum
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10),
      Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 10)]
  have htake : ∀ x ∈ (Nat.digits 10 n).take k, x < 10 :=
    fun x hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
  have hdrop : ∀ x ∈ (Nat.digits 10 n).drop k, x < 10 :=
    fun x hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)
  rw [Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10) ⟨rfl, htake⟩,
      Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10) ⟨rfl, hdrop⟩,
      ← List.sum_append_nat, List.take_append_drop]

theorem suffix_le (n k : ℕ) : digitSum (n % 10^k) ≤ digitSum n := by
  have := digitSum_split n k
  omega

private theorem bounded_sum (l : List ℕ) (h : ∀ x ∈ l, x ≤ 9) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem suffix_capacity (n k : ℕ) : digitSum (n % 10^k) ≤ 9*k := by
  let r := n % 10^k
  have ht : r < 10^k := Nat.mod_lt _ (by positivity)
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) r).2 ht
  exact (bounded_sum (Nat.digits 10 r) (fun x hx => by
    have := Nat.digits_lt_base (by decide : 1 < 10) hx
    omega)).trans (Nat.mul_le_mul_left 9 hlen)

theorem digitSum_shift (a k : ℕ) : digitSum (10^k*a) = digitSum a := by
  rcases a with _|a
  · simp
  · unfold digitSum
    rw [Nat.digits_base_pow_mul (by decide : 1 < 10) (Nat.succ_pos a), List.sum_append_nat]
    simp

/-- A base of at least ten has at most one exponent producing a given length. -/
theorem width_exp_unique {d k s e : ℕ} (hd : 10 ≤ d)
    (hs : Width (d^s) k) (he : Width (d^e) k) : s=e := by
  have mono : ∀ a b, a < b → Width (d^a) k → Width (d^b) k → False := by
    intro a b hab ha hb
    have h₁ : 10*d^a ≤ d^(a+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd
    have h₂ := Nat.pow_le_pow_right (show 0 < d by omega) hab
    exact (not_lt_of_ge (ha.1.trans (h₁.trans h₂))) hb.2
  rcases lt_trichotomy s e with h|h|h
  · exact False.elim (mono s e h hs he)
  · exact h
  · exact False.elim (mono e s h he hs)

/-- If the suffix of the only possible power already has too large a digit sum, the
length cannot occur for a fixed point. A trailing decimal shift may be stripped first. -/
theorem exclude_with_sum {d s n : ℕ} (hd : 10 ≤ d) (hs : Width (d^s) d)
    (hbad : s < digitSum (d^s)) (hfix : OeisA113010.a n = n) :
    (Nat.digits 10 n).length ≠ d := by
  intro hlen
  have hn : n ≠ 0 := by rintro rfl; simp [OeisA113010.a_0] at hfix
  change (Nat.digits 10 n).length ^ digitSum n = n at hfix
  rw [hlen] at hfix
  have width : Width n d := hlen ▸
    (show Width n (Nat.digits 10 n).length from
      ⟨Nat.base_pow_length_digits_le 10 n (by decide) hn, Nat.lt_base_pow_length_digits (by decide)⟩)
  have hwn : Width (d^digitSum n) d := by rwa [hfix]
  have he : digitSum n = s := width_exp_unique hd hwn hs
  rw [he] at hfix
  rw [hfix] at hbad
  omega

/-- At every left endpoint, removing the trailing zeros leaves (E-1)^(E-1). -/
theorem lower_digitSum (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let B := 10^w
    let E := 10^(w-t)
    digitSum ((B-w)^(E-1)) = digitSum ((E-1)^(E-1)) := by
  dsimp only
  have F := family t ht
  let w := 10^t
  let E := 10^(w-t)
  have h : 10^w - w = w*(E-1) := by rw [Nat.mul_sub, F.product, Nat.mul_one]
  change digitSum ((10^w-w)^(E-1)) = digitSum ((E-1)^(E-1))
  rw [h, mul_pow]
  change digitSum ((10^t)^(E-1)*(E-1)^(E-1)) = _
  rw [← pow_mul, digitSum_shift]

end A113010Gap
