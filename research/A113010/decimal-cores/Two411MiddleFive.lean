import PowerMiddle

/-! A measured slice of M and the geometric sum for its full range. -/
namespace A113010Gap.Two411.MiddleFive
open PrimeCarry PowerMiddle BinomialCarries Finset

set_option maxRecDepth 12000
set_option exponentiation.threshold 70000
local notation "headX" => ((2:ℕ)^rootExponent/10)
local notation "lastCol" => coreLength-1024
abbrev K := ZMod factor

def weight : ℕ := 24776680880121
def tenWeight : ℕ := 27873765990136

def midCarry := intervalCarry headX 8 factor 4096 lastCol
def allFive : K := weighted (weight:K) (remFive s) 4096 lastCol

private theorem numeric_geometric {m x z a t b n : K}
    (h : 9*(m+x)=(a-t)*8+(t-b)*n) (hc : (a-t)*8+(t-b)*n=9*z) : m+x=z := by
  have hi : (24088439744562:K)*9=1 := by decide +kernel
  calc m+x = (24088439744562:K)*(9*(m+x)) := by rw [← mul_assoc,hi,one_mul]
       _ = z := by rw [h,hc,← mul_assoc,hi,one_mul]

theorem whole_checksum : (midCarry:K)+allFive=11442982541639 := by
  have ht := full_geometric (a:=headX) (d:=8) (p:=factor) (e:=s) (l:=4096) (h:=lastCol)
    (u:=(tenWeight:K)) (w:=(weight:K)) factor_prime actual_power (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pa := cast_power_cert (p:=factor) (b:=tenWeight) (e:=4096) (d:=13) (z:=8547952449932)
    (by decide +kernel) (by decide +kernel)
  have pp := cast_power_cert (p:=factor) (b:=tenWeight) (e:=factor) (d:=45) (z:=27873765990136)
    (by decide +kernel) (by decide +kernel)
  have pb := cast_power_cert (p:=factor) (b:=tenWeight) (e:=lastCol) (d:=1358) (z:=24734294622651)
    (by decide +kernel) (by decide +kernel)
  have pn := cast_power_cert (p:=factor) (b:=2) (e:=s) (d:=1358) (z:=2113833737708)
    (by decide +kernel) (by decide +kernel)
  have pn' : (2:K)^s=2113833737708 := pn
  apply numeric_geometric (m:=(midCarry:K)) (x:=allFive) (a:=8547952449932) (t:=27873765990136)
    (b:=24734294622651) (n:=2113833737708) _ (by decide +kernel)
  simpa only [midCarry,allFive,pa,pp,pb,pn',Nat.cast_ofNat] using ht

private def suffixValue : ℕ := 2^32768*Certificate.powerMod 2 (5^32768) 1358 (s-32768)

private theorem suffix_exact : 2^s%10^32768=suffixValue := by
  rw [pure_suffix (by decide +kernel : 32768 ≤ s),remFive,suffixValue,
    Certificate.powerMod_eq _ _ _ _ (by decide +kernel)]

private theorem measured_block {p a d k N S V C H : ℕ} (hp : p.Prime)
    (hn : (10*a+d)^p=N) (hk : 0<k) (hk' : k≤p)
    (hs : digitSum (N%10^k)=S) (hv : N%10^k ≡ V [MOD p])
    (hc : p.Coprime (10^k)) (h9 : p.Coprime 9) (hC : 10^k*C+V ≡ d [MOD p])
    (hH : 9*H+(S+C) ≡ d [MOD p]) : carried a d p k ≡ H [MOD p] := by
  subst N
  have b := boundary_mod (a:=a) (b:=d) hp hk hk'
  have hb : carry a d p k ≡ C [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hc (hv.add_right_cancel (b.trans hC.symm))
  have f := prefix_balance_mod (a:=a) (b:=d) hp hk hk'
  rw [hs,add_comm S,add_assoc] at f
  exact Nat.ModEq.cancel_left_of_coprime h9 ((hb.add_left S).add_right_cancel (f.trans hH.symm))

/-- Split a decimal block into equal halves. The leaves are single digits. -/
private def countBlock : ℕ → ℕ → ℕ
  | 0,n => n
  | h+1,n => countBlock h (n%10^(2^h)) + countBlock h (n/10^(2^h))

private theorem countBlock_eq {h n : ℕ} (hn : n < 10^(2^h)) : countBlock h n = digitSum n := by
  induction h generalizing n with
  | zero =>
    have hl : n<10 := by simpa using hn
    interval_cases n <;> decide
  | succ h ih =>
    have hp : 0 < (10:ℕ)^(2^h) := by positivity
    have hx : n < 10^(2^h)*10^(2^h) := by
      simpa only [pow_succ 2 h,Nat.mul_two,pow_add] using hn
    rw [countBlock,ih (Nat.mod_lt _ hp),ih ((Nat.div_lt_iff_lt_mul hp).mpr hx)]
    exact digitSum_split n (2^h)

private theorem suffix_data : digitSum (2^s%10^32768)=147920 ∧ (2^s%10^32768)%factor=21966039065195 := by
  have hl : suffixValue < 10^(2^15) := by
    rw [← suffix_exact]
    exact Nat.mod_lt _ (by positivity)
  have hd : countBlock 15 suffixValue=147920 := by decide +kernel
  rw [suffix_exact]
  exact ⟨(countBlock_eq hl).symm.trans hd,by decide +kernel⟩

theorem through32768 : carried headX 8 factor 32768 ≡ 24041193438533 [MOD factor] :=
  measured_block (a:=headX) (d:=8) (p:=factor) (k:=32768) (N:=2^s) (S:=147920)
    (V:=21966039065195) (C:=425216606348) (H:=24041193438533) factor_prime actual_power
    (by decide) (by decide +kernel) suffix_data.1
    (suffix_data.2.trans (Nat.mod_eq_of_lt (by decide +kernel)).symm)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem interval_residue {a d p l h x y z : ℕ} (hh : l≤h)
    (hx : carried a d p l ≡ x [MOD p]) (hy : carried a d p h ≡ y [MOD p])
    (hz : x+z ≡ y [MOD p]) : intervalCarry a d p l h ≡ z [MOD p] := by
  have hf : carried a d p l + intervalCarry a d p l h = carried a d p h :=
    sum_range_add_sum_Ico (fun i => carry a d p (i+1)) hh
  rw [← hf] at hy
  exact hx.add_left_cancel (hy.trans hz.symm)

theorem measured_inside_M : intervalCarry headX 8 factor 4096 32768 ≡ 506240800238 [MOD factor] :=
  interval_residue (a:=headX) (d:=8) (p:=factor) (l:=4096) (h:=32768)
    (x:=23534952638295) (y:=24041193438533) (by decide) first_4096 through32768 (by decide +kernel)

private theorem cut_target {a d p l k h x y z : ℕ} (hl : l≤k) (hh : k≤h)
    (hx : intervalCarry a d p l k ≡ x [MOD p]) (he : x+y ≡ z [MOD p]) :
    intervalCarry a d p l h ≡ z [MOD p] ↔ intervalCarry a d p k h ≡ y [MOD p] := by
  have hf : intervalCarry a d p l k + intervalCarry a d p k h = intervalCarry a d p l h :=
    sum_Ico_consecutive _ hl hh
  rw [← hf]
  exact ⟨fun hp => hx.add_left_cancel (hp.trans he.symm),fun hp => (hx.add hp).trans he⟩

theorem after_measured_target : midCarry ≡ 13669323718305 [MOD factor] ↔
    intervalCarry headX 8 factor 32768 lastCol ≡ 13163082918067 [MOD factor] :=
  cut_target (a:=headX) (d:=8) (p:=factor) (l:=4096) (k:=32768) (h:=lastCol)
    (x:=506240800238) (y:=13163082918067) (z:=13669323718305)
    (by decide) (by decide +kernel) measured_inside_M (by decide +kernel)

end A113010Gap.Two411.MiddleFive
