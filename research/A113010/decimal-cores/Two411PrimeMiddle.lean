import Two411PrimeCarry
import DecimalPowerPrefix

/-! Certified leading 1024 digits and the residue test on the remaining columns. -/
namespace A113010Gap.Two411.PrimeCarry
open BinomialCarries CoreBounds DecimalPowerPrefix Finset

set_option maxRecDepth 16000
set_option exponentiation.threshold 5000
local notation "rootHead" => ((2:ℕ)^rootExponent / 10)
local notation "scale" => (10:ℕ)^1450
local notation "splitPoint" => coreLength-1024

/-- Leading block in ordinary decimal order. -/
def leading : ℕ := 5618073251535004264560471688410818593144907062049895999805667859721376150796163130584064917011640124078937825985242152787641021126429287300376082064500332800174119223819970210116046298094514604687730215796255068959849031195604152941923100045610892860500918591178911351946127046676247516624057697731534149298111667269107684082761235997932520852565523216128771450951012465388240804149540248444123237477416883420446777872277365337514246850905701413507314331453313474498466769111333444628975473652366012411859810272179287413001517315073856432898135282029512372985671717991453184119381365021839324680999860882884233897982585624030468712830481599065306376507342555408615429481477894285416769345594486349065077134614552606155167690830993558841014211654423268082817862934395813634941260772029227978444346067149936715742299519116556830689309461035075846624373827652129098423823516739570536723233166220862140661934599960137366014692105979515497877912750891190841867235874464310779237496138942055403684873321995380371901324031233201532

private theorem prefix_bounds :
    let v := run scale 1358 s
    v.place=splitPoint+1023 ∧ leading*scale≤v.lo*10^1023 ∧ v.hi*10^1023<(leading+1)*scale := by
  decide +kernel

theorem top1024 : 2^s/10^splitPoint=leading :=
  quotient_from_frame (N:=2^s) (T:=scale) (cut:=splitPoint) (shift:=1023) (P:=leading)
    (v:=run scale 1358 s) (by decide +kernel)
    (run_encloses (T:=scale) (by decide +kernel) 1358 s (by decide +kernel))
    prefix_bounds.1 prefix_bounds.2.1 prefix_bounds.2.2

theorem leading_digit_sum : digitSum leading = 4459 := by decide +kernel

theorem leading_mod : leading % factor = 6052258270498 := by decide +kernel

/-- Above the p-th raw coefficient, every carry is a quotient of the actual power. -/
private theorem upper_as_quotients {a b p N k L h P : ℕ} (hn : (10*a+b)^p=N)
    (hk : p≤k) (hL : L-k=h) (hp : N/10^k=P) :
    intervalCarry a b p k L = ∑ i ∈ range h, P/10^(i+1) := by
  unfold intervalCarry
  rw [sum_Ico_eq_sum_range,hL]
  apply sum_congr rfl
  intro i _
  rw [after_coefficients (by omega),hn, ← hp,Nat.div_div_eq_div_mul, ← pow_add,add_assoc]

/-- The sum of all positive-place quotients of a block can be certified by its digit sum. -/
private theorem quotient_sum {P h : ℕ} (hh : P<10^h) :
    digitSum P + 9*(∑ i ∈ range h, P/10^(i+1)) = P := by
  induction h generalizing P with
  | zero =>
    have : P=0 := by simpa using hh
    subst P
    simp [digitSum]
  | succ h ih =>
    have hq : P/10 < 10^h := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hh)
    have prev := ih hq
    have hd := digitSum_split P 1
    have small : ∀ j : ℕ, j<10 → digitSum j=j := by intro j hj; interval_cases j <;> decide
    simp only [pow_one, small _ (Nat.mod_lt _ (by decide : 0<10))] at hd
    rw [Finset.sum_range_succ']
    simp only [zero_add,pow_one]
    have shift (i : ℕ) : P/10^(i+1+1)=P/10/10^(i+1) := by
      rw [Nat.div_div_eq_div_mul,pow_succ (10:ℕ) (i+1),mul_comm]
    simp only [shift]
    have decom := Nat.mod_add_div P 10
    omega

private theorem upper_residue {P h p z S : ℕ} (hwidth : P<10^h) (hd : digitSum P=S)
    (hc : ((P-S)/9)%p=z) (hz : z<p) :
    (∑ i ∈ range h, P/10^(i+1)) ≡ z [MOD p] := by
  have hq := quotient_sum hwidth
  rw [hd] at hq
  have hs : (P-S)/9 = ∑ i ∈ range h, P/10^(i+1) := by omega
  exact (hs ▸ hc).trans (Nat.mod_eq_of_lt hz).symm

theorem last_1024 : intervalCarry rootHead 8 factor splitPoint coreLength ≡ 672473140671 [MOD factor] := by
  have he := upper_as_quotients (a:=rootHead) (b:=8) (p:=factor) (N:=2^s) (k:=splitPoint)
    (L:=coreLength) (h:=1024) (P:=leading) actual_power (by decide +kernel) (by decide +kernel) top1024
  exact (congrArg (·%factor) he).trans
    (upper_residue (P:=leading) (h:=1024) (p:=factor) (z:=672473140671) (S:=4459)
      (by decide +kernel) leading_digit_sum (by decide +kernel) (by decide +kernel))

private theorem two_intervals {a b p k j L : ℕ} (hj : k≤j) (hL : j≤L) :
    intervalCarry a b p k j + intervalCarry a b p j L = intervalCarry a b p k L :=
  sum_Ico_consecutive (fun i => carry a b p (i+1)) hj hL

private theorem three_intervals {a b p k j L : ℕ} (hj : k≤j) (hL : j≤L) :
    carried a b p k + (intervalCarry a b p k j + intervalCarry a b p j L) = carried a b p L := by
  rw [two_intervals hj hL]
  exact sum_range_add_sum_Ico (fun i => carry a b p (i+1)) (hj.trans hL)

private theorem interval_checksum {p x all lo mid hi b u v z : ℕ}
    (ht : x+9*all ≡ b [MOD p]) (hs : lo+(mid+hi)=all)
    (hl : lo ≡ u [MOD p]) (hh : hi ≡ v [MOD p]) (hc : z+9*(u+v) ≡ b [MOD p]) :
    x+9*mid ≡ z [MOD p] := by
  have he : (x+9*mid)+9*(lo+hi)=x+9*all := by rw [← hs]; ring
  rw [← he] at ht
  exact ((hl.add hh).mul_left 9).add_right_cancel (ht.trans hc.symm)

/-- The remaining sum determines every residue, including the test for zero below. -/
theorem middle_checksum : digitSum (2^s) + 9*intervalCarry rootHead 8 factor 4096 splitPoint
    ≡ 30111360164292 [MOD factor] := by
  apply interval_checksum (p:=factor) (all:=carried rootHead 8 factor coreLength)
    (lo:=carried rootHead 8 factor 4096) (hi:=intervalCarry rootHead 8 factor splitPoint coreLength)
    (b:=211383373778) (u:=23534952638295) (v:=672473140671)
    total_checksum _ first_4096 last_1024 (by decide +kernel)
  exact three_intervals (a:=rootHead) (b:=8) (p:=factor) (k:=4096) (j:=splitPoint)
    (L:=coreLength) (by decide +kernel) (by decide +kernel)

private theorem remove_upper {p D full mid hi u v w : ℕ} (hf : p∣D ↔ full ≡ w [MOD p])
    (hs : mid+hi=full) (hh : hi ≡ u [MOD p]) (hc : v+u ≡ w [MOD p]) :
    p∣D ↔ mid ≡ v [MOD p] := by
  rw [← hs] at hf
  constructor
  · exact fun h => hh.add_right_cancel ((hf.mp h).trans hc.symm)
  · exact fun h => hf.mpr ((h.add hh).trans hc)

theorem middle_test : factor ∣ digitSum (2^s) ↔
    intervalCarry rootHead 8 factor 4096 splitPoint ≡ 13669323718305 [MOD factor] :=
  remove_upper (p:=factor) (D:=digitSum (2^s)) (full:=intervalCarry rootHead 8 factor 4096 coreLength)
    (mid:=intervalCarry rootHead 8 factor 4096 splitPoint) (hi:=intervalCarry rootHead 8 factor splitPoint coreLength)
    (u:=672473140671) (v:=13669323718305) (w:=14341796858976)
    remaining_test (two_intervals (a:=rootHead) (b:=8) (p:=factor) (k:=4096) (j:=splitPoint) (L:=coreLength)
      (by decide +kernel) (by decide +kernel)) last_1024 (by decide +kernel)

theorem exclude_if_middle_differs
    (hm : ¬ intervalCarry rootHead 8 factor 4096 splitPoint ≡ 13669323718305 [MOD factor]) :
    ¬ ∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^411*2 := by
  intro h
  apply hm
  apply middle_test.mp
  rw [fixed_iff.mp h]
  exact factor_data.1

end A113010Gap.Two411.PrimeCarry
