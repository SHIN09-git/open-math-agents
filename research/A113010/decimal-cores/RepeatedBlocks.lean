import EndpointDigits

/-! A global digit-sum obstruction by frequency of full decimal blocks. -/
namespace A113010Gap

private theorem sum_one_digit {n : ℕ} (hn : n < 10) : digitSum n = n := by
  rcases n with _|n
  · decide
  · unfold digitSum
    rw [Nat.digits_of_lt 10 _ (by omega) hn]
    simp

private theorem zero_of_sum_zero (n : ℕ) (hz : digitSum n=0) : n=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! hn
    have h := digitSum_split n 1
    rw [pow_one, sum_one_digit (Nat.mod_lt _ (by decide))] at h
    have hdiv := ih (n/10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

private theorem unit_form (b n : ℕ) (hn : n < 10^b) (hS : digitSum n ≤ 1) :
    n=0 ∨ ∃ i < b, n=10^i := by
  induction b generalizing n with
  | zero => left; simpa using hn
  | succ b ih =>
    have h := digitSum_split n 1
    rw [pow_one, sum_one_digit (Nat.mod_lt _ (by decide))] at h
    have hq : n/10 < 10^b := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    by_cases hr : n%10=0
    · rcases ih (n/10) hq (by omega) with hz|⟨i,hi,hv⟩
      · left; omega
      · right
        refine ⟨i+1,by omega,?_⟩
        rw [pow_succ,← hv]
        omega
    · have := zero_of_sum_zero (n/10) (by omega)
      right
      exact ⟨0,by omega,by simp; omega⟩

/-- Exactly which block values have zero or one unit of digit sum. -/
def simpleBlocks (b : ℕ) : Finset ℕ := insert 0 ((Finset.range b).image (10^·))

private theorem list_inequality (b : ℕ) (l : List ℕ) (hb : ∀ a ∈ l, a < 10^b) :
    2*l.length ≤ (l.map digitSum).sum + 2*l.count 0 +
      ∑ i ∈ Finset.range b, l.count (10^i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have ha := hb a List.mem_cons_self
    let δ := fun i : ℕ => if a == 10^i then 1 else 0
    have step : 2 ≤ digitSum a + 2*(if a == 0 then 1 else 0) +
        ∑ i ∈ Finset.range b, δ i := by
      by_cases hS : digitSum a ≤ 1
      · rcases unit_form b a ha hS with rfl|⟨i,hi,hh⟩
        · simp; omega
        · have han : a ≠ 0 := by rw [hh]; positivity
          have hs₁ : digitSum a ≠ 0 := fun hz => han (zero_of_sum_zero a hz)
          have hone : δ i = 1 := by simp [δ,hh]
          have hh' : δ i ≤ ∑ j ∈ Finset.range b, δ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
          omega
      · omega
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.count_cons, Finset.sum_add_distrib]
    dsimp only [δ] at step
    omega

/-- If the digit sum is small relative to the number of blocks, at least one of
the b+1 values 0, 1, 10, ..., 10^(b-1) occurs many times. -/
theorem frequent_block (b : ℕ) (l : List ℕ) (hb : ∀ a ∈ l, a < 10^b) :
    ∃ v ∈ simpleBlocks b,
      2*l.length ≤ (l.map digitSum).sum + (b+2)*l.count v := by
  classical
  have hz : 0 ∈ simpleBlocks b := Finset.mem_insert_self _ _
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (simpleBlocks b) (fun x => l.count x) ⟨0,hz⟩
  refine ⟨v,hv,?_⟩
  have h₀ := hmax 0 hz
  have hsum : (∑ i ∈ Finset.range b, l.count (10^i)) ≤ b*l.count v := calc
    _ ≤ ∑ _i ∈ Finset.range b, l.count v := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    _ = _ := by simp
  have h := list_inequality b l hb
  rw [Nat.add_mul]
  omega

theorem block_digit_sum (b n : ℕ) (hb : 0 < b) :
    (((10^b).digits n).map digitSum).sum = digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simp [hz,digitSum]
    have hp : 1 < (10:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
    rw [Nat.digits_def' hp (by omega : 0 < n), List.map_cons,List.sum_cons,
      ih (n/10^b) (Nat.div_lt_self (by omega) hp), digitSum_split]

private theorem covers (b n k : ℕ) (hb : 0 < b) (hn : Width n k) :
    k ≤ b*((10^b).digits n).length := by
  have hp : 1 < (10:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  have h := Nat.lt_base_pow_length_digits (m:=n) hp
  rw [← pow_mul] at h
  by_contra! hh
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hh
  rw [pow_succ] at hpow
  have := hn.1
  omega

/-- A width and a digit sum give a lower bound on the multiplicity of one explicit
class of blocks. The block list is the radix-10^b expansion, without leading zeros. -/
theorem repeated_for_width (b n k L₀ : ℕ) (hb : 0 < b) (hn : Width n k)
    (hcount : b*(L₀-1) < k) :
    ∃ v ∈ simpleBlocks b, 2*L₀ ≤ digitSum n + (b+2)*((10^b).digits n).count v := by
  have hbnd := covers b n k hb hn
  have hl : L₀ ≤ ((10^b).digits n).length := by
    by_contra! h
    have := Nat.mul_le_mul_left b (show ((10^b).digits n).length ≤ L₀-1 by omega)
    omega
  have hp : 1 < (10:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  obtain ⟨v,hv,hh⟩ := frequent_block b ((10^b).digits n) (fun _ hi => Nat.digits_lt_base hp hi)
  rw [block_digit_sum _ _ hb] at hh
  exact ⟨v,hv,by omega⟩

private theorem cancel_shift {n r k : ℕ} (h : Width (10^r*n) (r+k)) : Width n k := by
  obtain ⟨hl,hr⟩ := h
  rw [pow_add, show 10*(10^r*n)=10^r*(10*n) by ring] at hl
  rw [pow_add] at hr
  exact ⟨Nat.le_of_mul_le_mul_left hl (by positivity), Nat.lt_of_mul_lt_mul_left hr⟩

/-- Width of the power at the original left endpoint after its decimal zeros are removed. -/
theorem lower_core_width (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let m := w-t
    let s := 10^m-1
    Width (s^s) (m*s) := by
  let w := 10^t
  let m := w-t
  let s := 10^m-1
  have F := family t ht
  have hp : w*(10^m) = 10^w := F.product
  have heq : 10^w-w=w*s := by dsimp [s]; rw [Nat.mul_sub,hp,Nat.mul_one]
  have hx : t ≤ w := (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_left (by decide) t)
  have hw : t+m=w := by dsimp [m]; omega
  have hdig : Width ((10^w-w)^s) (10^w-w) := (sieve_gap t ht).1.1
  rw [heq,mul_pow] at hdig
  change Width ((10^t)^s*s^s) (w*s) at hdig
  rw [← pow_mul,← hw,Nat.add_mul] at hdig
  exact cancel_shift hdig

/-- A necessary repetition condition for each of the original left endpoints. -/
theorem lower_repeated (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let m := w-t
    let s := 10^m-1
    digitSum (s^s)=s →
    ∃ v ∈ simpleBlocks m, s ≤ (m+2)*((10^m).digits (s^s)).count v := by
  let w := 10^t
  let m := w-t
  let s := 10^m-1
  change digitSum (s^s)=s → _
  intro he
  have hxt := (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 10) t)
  have hm : 0 < m := by dsimp [w,m]; omega
  have hs : 0 < s := by
    have := (one_lt_pow₀ (by decide : 1 < (10:ℕ)) hm.ne')
    dsimp [s]; omega
  have hg : m*(s-1) < m*s := Nat.mul_lt_mul_of_pos_left (by omega) hm
  obtain ⟨v,hv,h⟩ := repeated_for_width m (s^s) (m*s) s hm (lower_core_width t ht) hg
  rw [he] at h
  exact ⟨v,hv,show s ≤ (m+2)*((10^m).digits (s^s)).count v by omega⟩

private theorem round_second_bound (y : ℕ) (h : 10^98-1 ≤ (98+2)*y) :
    10^96 ≤ y := by
  norm_num at h ⊢
  omega

private theorem lower_with_parameters (t m s : ℕ) (ht : 0 < t)
    (hm : 10^t-t=m) (hs : 10^m-1=s) :
    digitSum (s^s)=s →
    ∃ v ∈ simpleBlocks m, s ≤ (m+2)*((10^m).digits (s^s)).count v := by
  have H := lower_repeated t ht
  dsimp only at H
  rwa [hm,hs] at H

/-- In the second original window a fixed left endpoint would require 10^96 copies
of one particular 98-digit block, padded to width 98. -/
theorem lower_second_repeated (s : ℕ) (hs : 10^98-1=s) (hS : digitSum (s^s)=s) :
    ∃ v ∈ simpleBlocks 98, 10^96 ≤ ((10^98).digits (s^s)).count v := by
  obtain ⟨v,hv,hh⟩ := lower_with_parameters 2 98 s (by decide) (by decide) hs hS
  exact ⟨v,hv,round_second_bound _ (hs.le.trans hh)⟩

/-- The corresponding restriction at every original right endpoint. -/
theorem upper_repeated (t : ℕ) (ht : 0 < t) :
    let w := 10^t
    let B := 10^w
    let s := 10^(w-t)+13
    let d := B+13*w+6
    digitSum (d^s)=s →
    ∃ v ∈ simpleBlocks w, s+2 ≤ (w+2)*((10^w).digits (d^s)).count v := by
  let w := 10^t
  let s := 10^(w-t)+13
  let d := 10^w+13*w+6
  change digitSum (d^s)=s → _
  intro he
  have F := family t ht
  have hp : w*10^(w-t)=10^w := F.product
  have hd : d=w*s+6 := by dsimp [d,s]; rw [Nat.mul_add,hp]; ring
  have hw : 0 < w := by dsimp [w]; positivity
  have hg : w*((s+1)-1) < d := by rw [hd]; simp
  obtain ⟨v,hv,h⟩ := repeated_for_width w (d^s) d (s+1) hw (sieve_gap t ht).2.1.1 hg
  rw [he] at h
  exact ⟨v,hv,show s+2 ≤ (w+2)*((10^w).digits (d^s)).count v by omega⟩

end A113010Gap
