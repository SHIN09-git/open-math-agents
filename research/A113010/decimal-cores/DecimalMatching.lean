import EndpointDigits

/-! Decimal words with prescribed end blocks, digit sum and a congruence.
The two middle blocks are a word and its digitwise nines-complement. -/
namespace A113010Gap.DecimalMatching

/-- Attach a zero-padded block of width w on the right. -/
def joinBlock (a w b : ℕ) := a*10^w+b

private theorem cut {a w b : ℕ} (hb : b < 10^w) :
    joinBlock a w b / 10^w = a ∧ joinBlock a w b % 10^w = b := by
  have hp : 0 < (10:ℕ)^w := by positivity
  constructor
  · rw [joinBlock,mul_comm a,Nat.mul_add_div hp,Nat.div_eq_of_lt hb,Nat.add_zero]
  · simp [joinBlock,Nat.mod_eq_of_lt hb]

private theorem joined_sum {a w b : ℕ} (hb : b < 10^w) :
    digitSum (joinBlock a w b) = digitSum a + digitSum b := by
  have h := digitSum_split (joinBlock a w b) w
  rw [(cut hb).1,(cut hb).2] at h
  omega

private theorem small_sum {a : ℕ} (ha : a < 10) : digitSum a = a := by
  interval_cases a <;> decide

/-- Every sum in the available interval occurs in a zero-padded block. -/
theorem fill {w t : ℕ} (ht : t ≤ 9*w) : ∃ z < 10^w, digitSum z = t := by
  induction w generalizing t with
  | zero =>
    have : t=0 := by omega
    exact ⟨0,by decide,by simp [digitSum,this]⟩
  | succ w ih =>
    let v := min 9 t
    have hv : v < 10 := by dsimp [v]; omega
    have hr : t-v ≤ 9*w := by dsimp [v]; omega
    obtain ⟨z,hz,hs⟩ := ih hr
    refine ⟨joinBlock z 1 v, ?_, ?_⟩
    · simp only [joinBlock,pow_succ]
      omega
    · rw [joined_sum (by simpa using hv),hs,small_sum hv]
      dsimp [v]; omega

/-- The two length-w words have sum 9 at every position, including padded zeros. -/
theorem complementary_sum {w x : ℕ} (hx : x < 10^w) :
    digitSum x + digitSum (10^w-1-x) = 9*w := by
  induction w generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this,digitSum]
  | succ w ih =>
    have hv : x%10 < 10 := Nat.mod_lt _ (by decide)
    have ht : x/10 < 10^w := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2 (by simpa [pow_succ] using hx)
    have hx' := Nat.mod_add_div x 10
    have hc : 10^(w+1)-1-x = joinBlock (10^w-1-x/10) 1 (9-x%10) := by
      simp only [pow_succ,joinBlock]
      omega
    have hs := digitSum_split x 1
    simp only [pow_one,small_sum hv] at hs
    have hd : 9-x%10 < 10 := by omega
    rw [hc, joined_sum (by simpa using hd), small_sum hd]
    have hh := ih ht
    omega

private theorem joined_cut_twice {a f z w b : ℕ} (hz : z < 10^f) (hb : b < 10^w) :
    joinBlock (joinBlock a f z) w b / 10^(f+w) = a := by
  rw [pow_add,mul_comm (10^f),← Nat.div_div_eq_div_mul,(cut hb).1,(cut hz).1]

private theorem affine_residue {c q : ℕ} (hq : 0 < q) (hc : c.Coprime q) (a r : ℕ) :
    ∃ x < q, a+(x+1)*c ≡ r [MOD q] := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime c hc
  let z : ZMod q := ((r:ZMod q)-a) * (↑u⁻¹ : ZMod q) - 1
  refine ⟨z.val, ZMod.val_lt z, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (a:ZMod q) + (z+1)*(u : ZMod q) = r
  simp [z,mul_assoc]

/-- Keeping both ends and one congruence while prescribing the digit sum.
The modulus q may be as large as 10^w if it is coprime to 10^w - 1. -/
theorem match_ends {N f w t q v : ℕ}
    (hq : 0 < q) (hqsize : q ≤ 10^w) (hcop : (10^w-1).Coprime q)
    (hlo : digitSum (N / 10^(f+2*w+t)) + digitSum (N % 10^t) + 9*w ≤ v)
    (hhi : v ≤ digitSum (N / 10^(f+2*w+t)) + digitSum (N % 10^t) + 9*w + 9*f) :
    ∃ y, y / 10^(f+2*w+t) = N / 10^(f+2*w+t) ∧
      y % 10^t = N % 10^t ∧ y ≡ N [MOD q*10^t] ∧ digitSum y = v := by
  let p := N / 10^(f+2*w+t)
  let r := N % 10^t
  let B := 10^w
  let sum0 := digitSum p + digitSum r + 9*w
  change sum0 ≤ v at hlo
  change v ≤ sum0 + 9*f at hhi
  obtain ⟨z,hz,hsz⟩ := fill (show v-sum0 ≤ 9*f by omega)
  let P := joinBlock p f z
  obtain ⟨x,hx,hmod⟩ := affine_residue hq hcop (P*10^(2*w)) (N/10^t)
  have hxB : x < B := hx.trans_le hqsize
  have hcB : B-1-x < B := by omega
  let C := joinBlock x w (B-1-x)
  have hC : C=(x+1)*(B-1) := by
    dsimp only [C,joinBlock]
    change x*B+(B-1-x)=(x+1)*(B-1)
    rw [Nat.mul_sub,add_mul]; omega
  have hbound : C < 10^(2*w) := by
    rw [two_mul,pow_add]
    change x*B+(B-1-x) < B*B
    calc
      _ < (x+1)*B := by rw [add_mul]; omega
      _ ≤ B*B := Nat.mul_le_mul_right _ hxB
  have hsc : digitSum C=9*w := by
    rw [show C=joinBlock x w (B-1-x) from rfl,joined_sum hcB]
    exact complementary_sum hxB
  let H := joinBlock P (2*w) C
  have hHC : H ≡ N/10^t [MOD q] := by
    change P*10^(2*w)+C ≡ _ [MOD q]
    rw [hC]; exact hmod
  have hr : r < 10^t := Nat.mod_lt _ (by positivity)
  refine ⟨joinBlock H t r, ?_, (cut hr).2, ?_, ?_⟩
  · calc
      _ = H / 10^(f+2*w) := by
        rw [pow_add,mul_comm (10^(f+2*w)),← Nat.div_div_eq_div_mul,(cut hr).1]
      _ = p := joined_cut_twice (a:=p) hz hbound
  · have h := (hHC.mul_right' (10^t)).add_right r
    have hN : N / 10^t * 10^t + r = N := Nat.div_add_mod' N (10^t)
    simpa only [joinBlock,hN] using h
  · rw [joined_sum hr,show H=joinBlock P (2*w) C from rfl,joined_sum hbound,
        show P=joinBlock p f z from rfl, joined_sum hz, hsz, hsc]
    dsimp [sum0] at *
    omega

end A113010Gap.DecimalMatching
