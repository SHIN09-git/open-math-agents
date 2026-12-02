import AdaptivePell
import Mathlib.NumberTheory.LucasPrimality

/-! Lucas certificates for the primes in the two examples, and exact order checks.
Each row gives n, a witness, and the complete factorization of n-1.
Repeated factors are written with multiplicity. -/
namespace A113609.Quotient
open MinusOne

def R : ℕ := 8815541215844854753529030103160400105109303721
def P : ℕ := R^3-2
def Q : ℕ := (R^2+R+1)/3

private structure Row where
  n : ℕ
  base : ℕ
  factors : List ℕ

private def Row.arithmetic (c : Row) : Prop :=
  c.n-1=c.factors.prod ∧ binPow (c.base:ZMod c.n) (c.n-1)=1 ∧
  ∀ f∈c.factors, binPow (c.base:ZMod c.n) ((c.n-1)/f)≠1

private instance (c : Row) : Decidable c.arithmetic := by
  unfold Row.arithmetic
  infer_instance

private def checkRows : List Row → Bool
  | [] => true
  | c::cs => checkRows cs && decide c.arithmetic && c.factors.all fun f =>
      if f<3000 then decide f.Prime else (cs.map Row.n).contains f

private theorem factor_mem {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ e∈L, Nat.Prime e) (hd : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using hd))
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp x (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun e he => hp e (by simp [he])) h))

private theorem sound (cs : List Row) (ok : checkRows cs=true) :
    ∀ n∈cs.map Row.n, Nat.Prime n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have prior := ih ok.1.1
    obtain ⟨prod,full,tests⟩ := ok.1.2
    have factors (f : ℕ) (mem : f∈c.factors) : f.Prime := by
      have chk := ok.2 f mem
      by_cases small : f<3000
      · simpa [small] using chk
      · exact prior f (by simpa [small] using chk)
    intro n mem
    rcases List.mem_cons.mp (show n∈c.n::cs.map Row.n from mem) with first|rest
    · subst n
      apply lucas_primality c.n (c.base:ZMod c.n)
      · simpa only [binPow_eq] using full
      · intro q hq hd
        rw [prod] at hd
        simpa only [binPow_eq] using tests q (factor_mem hq c.factors factors hd)
    · exact prior n rest

private def rows : List Row := [
  ⟨685088915394631358238487262230776188633338174416690297167310754212959044501032753436652945546259213234139692997831576746109847887784274359, 23, [2, 967, 1009, 172448669124077, 2133791823313958219689, 1370417189337613735857377, 696200953523132308271466535915243382613078806084850925181477375952755753]⟩,
  ⟨696200953523132308271466535915243382613078806084850925181477375952755753, 3, [2, 2, 2, 34253, 2540656853133785027119765188141343030585199858716210715782111698073]⟩,
  ⟨2540656853133785027119765188141343030585199858716210715782111698073, 5, [2, 2, 2, 3, 7, 6278873317501387, 125794097016048023, 19146735934367389757671178114579]⟩,
  ⟨19146735934367389757671178114579, 2, [2, 181, 1023221, 47363059, 1091382506540971]⟩,
  ⟨1091382506540971, 13, [2, 3, 5, 7, 57493, 90394649]⟩,
  ⟨90394649, 3, [2, 2, 2, 3191, 3541]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3191, 11, [2, 5, 11, 29]⟩,
  ⟨57493, 5, [2, 2, 3, 3, 1597]⟩,
  ⟨47363059, 2, [2, 3, 3, 2631281]⟩,
  ⟨2631281, 3, [2, 2, 2, 2, 5, 31, 1061]⟩,
  ⟨1023221, 2, [2, 2, 5, 11, 4651]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨125794097016048023, 5, [2, 73, 861603404219507]⟩,
  ⟨861603404219507, 2, [2, 13, 317, 1553, 67313681]⟩,
  ⟨67313681, 3, [2, 2, 2, 2, 5, 7, 71, 1693]⟩,
  ⟨6278873317501387, 2, [2, 3, 7, 71, 2105591320423]⟩,
  ⟨2105591320423, 3, [2, 3, 3, 17, 23, 691, 432959]⟩,
  ⟨432959, 7, [2, 71, 3049]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨34253, 2, [2, 2, 8563]⟩,
  ⟨8563, 2, [2, 3, 1427]⟩,
  ⟨1370417189337613735857377, 3, [2, 2, 2, 2, 2, 17, 2519149245105907602679]⟩,
  ⟨2519149245105907602679, 3, [2, 3, 7, 6958349, 8619824031691]⟩,
  ⟨8619824031691, 2, [2, 3, 5, 323207, 888989]⟩,
  ⟨888989, 2, [2, 2, 222247]⟩,
  ⟨222247, 3, [2, 3, 3, 12347]⟩,
  ⟨12347, 2, [2, 6173]⟩,
  ⟨6173, 2, [2, 2, 1543]⟩,
  ⟨323207, 5, [2, 13, 31, 401]⟩,
  ⟨6958349, 2, [2, 2, 1739587]⟩,
  ⟨1739587, 2, [2, 3, 383, 757]⟩,
  ⟨2133791823313958219689, 11, [2, 2, 2, 3, 61, 73, 2683, 945103, 7873871]⟩,
  ⟨7873871, 11, [2, 5, 251, 3137]⟩,
  ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨945103, 3, [2, 3, 67, 2351]⟩,
  ⟨172448669124077, 2, [2, 2, 193, 569, 392581907]⟩,
  ⟨392581907, 2, [2, 3919, 50087]⟩,
  ⟨50087, 5, [2, 79, 317]⟩,
  ⟨3919, 3, [2, 3, 653]⟩,
  ⟨25904588976086460008853814233777671989504319874696252163179942106935310770274309606177916521, 58, [2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 17, 19, 31, 41, 61, 97, 151, 241, 257, 331, 641, 673, 1321, 65537, 6700417, 2376208887226333, 1236639486709848021692116779277]⟩,
  ⟨1236639486709848021692116779277, 5, [2, 2, 3, 421, 577, 3672037, 115530567348516137]⟩,
  ⟨115530567348516137, 3, [2, 2, 2, 199, 563, 18679, 6900679]⟩,
  ⟨6900679, 3, [2, 3, 3, 383371]⟩,
  ⟨383371, 10, [2, 3, 5, 13, 983]⟩,
  ⟨18679, 6, [2, 3, 11, 283]⟩,
  ⟨3672037, 7, [2, 2, 3, 3, 102001]⟩,
  ⟨102001, 31, [2, 2, 2, 2, 3, 5, 5, 5, 17]⟩,
  ⟨2376208887226333, 2, [2, 2, 3, 461, 429538844401]⟩,
  ⟨429538844401, 11, [2, 2, 2, 2, 3, 5, 5, 19, 61, 61, 61, 83]⟩,
  ⟨8815541215844854753529030103160400105109303721, 47, [2, 2, 2, 3, 3, 5, 7, 11, 13, 13, 17, 19, 31, 41, 61, 97, 151, 241, 257, 331, 641, 673, 1321, 65537, 6700417]⟩,
  ⟨6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩,
  ⟨17449, 14, [2, 2, 2, 3, 727]⟩,
  ⟨65537, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem checked : checkRows rows=true := by decide +kernel

theorem witness_primes : R.Prime ∧ P.Prime ∧ Q.Prime :=
  ⟨sound rows checked R (by decide +kernel), sound rows checked P (by decide +kernel),
   sound rows checked Q (by decide +kernel)⟩

/-- The second upper prime for the same P. Its exact orders are certified below. -/
def otherR : ℕ := 107071350799735077978085385868344940547886281
def otherOrder : ℕ := (Q-1)/1064

private def otherRow : Row := ⟨otherR, 43, [2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 31, 41, 61, 97, 151, 241, 257, 331, 641, 673, 1321, 65537, 6700417]⟩
private def orderFactors : List ℕ := [3, 3, 5, 11, 13, 13, 17, 31, 41, 61, 97, 151, 241, 257, 331, 641, 673, 1321, 65537, 6700417, 2376208887226333, 1236639486709848021692116779277]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem other_prime : otherR.Prime :=
  sound (otherRow::rows) (by decide +kernel) otherR (by
    simp only [List.map_cons,List.mem_cons]; exact Or.inl rfl)

private theorem orderFactors_prime : ∀ f∈orderFactors, Nat.Prime f := by
  have data : ∀ f∈orderFactors, (if f<3000 then decide f.Prime else (rows.map Row.n).contains f)=true :=
    by decide +kernel
  intro f h
  by_cases small : f<3000
  · simpa [small] using data f h
  · exact sound rows checked f (by simpa [small] using data f h)

private theorem order_certificate (m : ℕ) (full : binPow (otherR:ZMod m) otherOrder=1)
    (test : ∀ f∈orderFactors, binPow (otherR:ZMod m) (otherOrder/f)≠1) :
    orderOf (otherR:ZMod m)=otherOrder := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel : 0<otherOrder)
  · simpa only [binPow_eq] using full
  · intro f hf dvd
    have eq : otherOrder=orderFactors.prod := by decide +kernel
    rw [eq] at dvd
    simpa only [binPow_eq] using test f (factor_mem hf orderFactors orderFactors_prime dvd)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem other_orders : orderOf (otherR:ZMod Q)=otherOrder ∧
    orderOf (otherR:ZMod (P+1))=otherOrder := by
  constructor <;> apply order_certificate <;> decide +kernel

end A113609.Quotient
