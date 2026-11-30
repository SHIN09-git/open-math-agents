import CorePowerBounds

/-! A finite row of exact length and mod-nine tests for all exponents at prescribed lengths. -/
namespace A113010Gap.CoreBounds

def firstExp (d Q A : ℕ) := (d*Q-Q)/(A+1)+1
def lastExp (d Q A : ℕ) := (d*Q-1)/A

def reducedExp (s : ℕ) := if s<2 then s else 2+(s-2)%6
def reducedValue (u s : ℕ) := u^(reducedExp s)%9

private theorem reduce_mod (u s : ℕ) : u^s ≡ u^(reducedExp s) [MOD 9] := by
  by_cases hsmall : s<2
  · simp only [reducedExp,if_pos hsmall]; rfl
  have tab : ∀ z : Fin 9, z.val^8 ≡ z.val^2 [MOD 9] := by decide +kernel
  have h := Nat.mod_modEq u 9
  have h8 : u^8 ≡ u^2 [MOD 9] := (h.symm.pow 8).trans
    ((tab ⟨u%9,Nat.mod_lt _ (by decide)⟩).trans (h.pow 2))
  have cyc : ∀ k : ℕ, u^(2+6*k) ≡ u^2 [MOD 9] := by
    intro k
    induction k with
    | zero => exact Nat.ModEq.refl _
    | succ k ih =>
      rw [show 2+6*(k+1)=(2+6*k)+6 by omega,pow_add]
      exact (ih.mul_right _).trans (by rwa [← pow_add])
  let r := (s-2)%6
  let k := (s-2)/6
  have he : s=(2+6*k)+r := by dsimp [k,r]; omega
  rw [reducedExp, if_neg hsmall]
  calc
    u^s = u^(2+6*k)*u^r := by rw [← pow_add,← he]
    _ ≡ u^2*u^r [MOD 9] := (cyc k).mul_right _
    _ = u^(2+r) := (pow_add _ _ _).symm

private theorem mod_iff (u k s : ℕ) : (10^k*u)^s ≡ s [MOD 9] ↔ reducedValue u s=s%9 := by
  have hb : 10^k*u ≡ u [MOD 9] := by
    simpa only [one_pow,one_mul] using ((show 10 ≡ 1 [MOD 9] by decide).pow k).mul_right u
  have h := (hb.pow s).trans (reduce_mod u s)
  change ((10^k*u)^s)%9 = s%9 ↔ _
  rw [show ((10^k*u)^s)%9 = u^(reducedExp s)%9 from h]
  rfl

private theorem span {u k Q p s : ℕ} (hq : 0<Q) (hk : 0<k) (hu : 2≤u) (hr : Rate u Q p)
    (hw : Width ((10^k*u)^s) (10^k*u)) :
    firstExp (10^k*u) Q (k*Q+p) ≤ s ∧ s ≤ lastExp (10^k*u) Q (k*Q+p) := by
  let d := 10^k*u
  let A := k*Q+p
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 2 ≤ d := hu.trans (by simpa [d] using
    (Nat.mul_le_mul_right u (Nat.pow_pos (n:=k) (by decide : 0 < 10))))
  have hs : 0 < s := by
    by_contra! hz
    have h0 : s=0 := by omega
    have hlow : 10^d ≤ 10 := by simpa [h0,d] using hw.1
    have h100 := Nat.pow_le_pow_right (by decide : 0 < 10) hd
    omega
  obtain ⟨hup,hlo⟩ := necessary hs hq (shift_rate k hr) hw
  change A*s < d*Q at hup
  change d*Q < Q+(A+1)*s at hlo
  constructor
  · change (d*Q-Q)/(A+1) < s
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<A+1)).mpr
    rw [mul_comm s]
    have hpos := Nat.mul_pos (show 0 < A+1 by omega) hs
    omega
  · change s ≤ (d*Q-1)/A
    apply (Nat.le_div_iff_mul_le hA).mpr
    rw [mul_comm s]
    omega

/-- Each retained index verifies both inner bounds; each discarded one excludes
every exponent by either width or the finite periodic mod-nine calculation. -/
def rowTest (u Q p k : ℕ) (keep : List ℕ) : Prop :=
  let d := 10^k*u
  let A := k*Q+p
  let lo := firstExp d Q A
  let hi := lastExp d Q A
  if k ∈ keep then
    lo=hi ∧ 0<hi ∧ d*Q ≤ Q+A*hi ∧ (A+1)*hi ≤ d*Q ∧ reducedValue u hi=hi%9
  else hi<lo ∨ (lo=hi ∧ reducedValue u hi≠hi%9)

instance (u Q p k : ℕ) (keep : List ℕ) : Decidable (rowTest u Q p k keep) := by
  unfold rowTest
  infer_instance

theorem row_exact {u k Q p s : ℕ} {keep : List ℕ} (hq : 0<Q) (hk : 0<k) (hu : 2≤u)
    (hr : Rate u Q p) (hrow : rowTest u Q p k keep) :
    Pass (10^k*u) s ↔ k ∈ keep ∧ s=lastExp (10^k*u) Q (k*Q+p) := by
  let d := 10^k*u
  let A := k*Q+p
  let lo := firstExp d Q A
  let hi := lastExp d Q A
  by_cases hm : k ∈ keep
  · simp only [rowTest,if_pos hm] at hrow
    obtain ⟨hsame,hpos,hl,hh,hmod⟩ := hrow
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := span hq hk hu hr h.1
      exact ⟨hm,by omega⟩
    · rintro ⟨_,rfl⟩
      exact ⟨sufficient hpos hq (shift_rate k hr) hl hh,(mod_iff _ _ _).mpr hmod⟩
  · simp only [rowTest,if_neg hm] at hrow
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := span hq hk hu hr h.1
      have hs := (mod_iff u k s).mp h.2
      rcases hrow with hx|⟨he,hv⟩
      · omega
      · have heq : s=lastExp (10^k*u) Q (k*Q+p) := by omega
        exact (hv (heq ▸ hs)).elim
    · rintro ⟨hh,_⟩
      exact (hm hh).elim

end A113010Gap.CoreBounds

