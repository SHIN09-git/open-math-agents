import QuotientLocal
import ClassWitness
import OddPowerGap

/-! Odd order three can either force an exclusion or survive the class test. -/
namespace A113609.Quotient
open Mirror

theorem cubic_factor_order {r q : ℕ} (hr : 1<r) (phi : q∣r^2+r+1) (nr : ¬q∣r-1) :
    orderOf (r:ZMod q)=3 := by
  have root : (r:ZMod q)^2+r+1=0 := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr phi)
  apply orderOf_eq_prime
  · linear_combination ((r:ZMod q)-1)*root
  · intro eq
    have h : r ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
    exact nr ((Nat.modEq_iff_dvd' hr.le).mp h.symm)

theorem witness_residues :
    P≡K-1 [MOD K] ∧ R≡1 [MOD K] ∧ P+1=(R-1)*(3*Q) ∧
    25*10^36<Q ∧ Q^1∣3*Q ∧ ¬Q^2∣3*Q ∧ orderOf (R:ZMod Q)=3 ∧
    orderOf (R:ZMod (P+1))=3 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,cubic_factor_order (by decide) (by decide +kernel)
    (by decide +kernel),?_⟩
  apply orderOf_eq_prime <;> decide +kernel

/-- These explicit prime bases simultaneously pass both necessary tests at b=3. -/
theorem witness_passes_both : (R:ZMod (P+1))^3=1 ∧
    2*3∣Nat.card (ClassGroup WitnessOrder) :=
  ⟨by decide +kernel,witness_class_number⟩

/-- A positive Pell point excludes the cubic example with proper odd exponents. -/
theorem witness_no_gap {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (ob : Odd b) : P^a+2≠R^b := by
  intro gap
  obtain ⟨hr,hp,_⟩ := witness_primes
  obtain ⟨i,hi⟩ := ClassPell.large_gap_odd_lower hp hr (by decide) ha hb gap
  obtain ⟨j,hj⟩ := ob
  have eq : P^(2*(i-1)+3)+2=R^(2*(j-1)+3) := by
    rwa [show 2*(i-1)+3=a by omega,show 2*(j-1)+3=b by omega]
  have div := A113609.product_dvd_pell_y hp hr (by decide) (by decide) (by decide +kernel) eq
    (x:=(P:ℤ)+1) (y:=(R:ℤ)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬(P:ℤ)*R∣(R:ℤ)) div

/-- The upper coefficient and dyadic reduced-form count for this fixed P. -/
def formCap : ℕ :=
  let B := Nat.sqrt (8*P/3)
  B*(B.log2+1)

theorem other_data : otherR=9*K+1 ∧ P+1=(otherR-1)*(247*Q) ∧ Odd otherOrder ∧
    10^88≤otherOrder ∧ otherOrder<10^89 ∧ formCap<2*otherOrder := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

/-- Supply the positive class number and its classical reduced-form upper
bound. The odd order is already too large for any compatible exponent. -/
theorem other_class_exclusion {b H : ℕ} (hb : 0<b) (positive : 0<H) (bound : H≤formCap)
    (cls : 2*b∣H) : (otherR:ZMod (P+1))^b≠1 := by
  intro pw
  have d := orderOf_dvd_of_pow_eq_one pw
  rw [other_orders.2] at d
  have le := Nat.le_of_dvd hb d
  have le' := Nat.le_of_dvd positive cls
  have strict := other_data.2.2.2.2.2
  omega

/-- The same prime pair is also excluded without any class-number input. -/
theorem other_no_gap {a b : ℕ} (ha : 2≤a) (hb : 2≤b) : P^a+2≠otherR^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower witness_primes.2.1 other_prime (by decide +kernel) ha hb gap
  have forced : 3∣orderOf (otherR:ZMod Q) := by rw [other_orders.1]; decide +kernel
  have d := order_factor_forces_quotient witness_primes.2.1.pos other_prime.one_lt oa
    (by omega) (by decide +kernel) other_data.2.1 (dvd_mul_left Q 247) Nat.prime_three
    (by decide) (by decide +kernel) forced gap
  exact (by decide +kernel : ¬3∣247*Q) d

/-- There are arbitrarily large prime factors giving order exactly three,
even with the prescribed upper-base congruence. -/
theorem unbounded_cubic_primes (B : ℕ) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ B<q ∧ 3<q ∧ 3<r ∧ K∣r-1 ∧
      orderOf (r:ZMod q)=3 := by
  let N := K*(B+3).factorial
  have hn : N≠0 := Nat.mul_ne_zero (by decide : K≠0) (Nat.factorial_ne_zero _)
  obtain ⟨r,rl,hr,prog⟩ := Nat.forall_exists_prime_gt_and_modEq 3 hn (Nat.coprime_one_left N)
  have dv := (Nat.modEq_iff_dvd' hr.one_le).mp prog.symm
  have dk : K∣r-1 := (dvd_mul_right K _).trans dv
  obtain ⟨u,hu⟩ := (show 3∣r-1 from (by decide : 3∣K).trans dk)
  have ru : r=3*u+1 := by omega
  let T := (r-1)*(u+1)+1
  have big : T≠1 := by dsimp [T]; have := Nat.le_mul_of_pos_right (r-1) (by omega : 0<u+1); omega
  obtain ⟨q,hq,qt⟩ := Nat.exists_prime_and_dvd big
  have nr : ¬q∣r-1 := by
    intro eq
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left eq (u+1))).mp qt)
  have qbig : B+3<q := by
    by_contra! le
    exact nr ((dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos le) K).trans dv)
  have phi : r^2+r+1=3*T := by dsimp [T]; rw [hu,ru]; ring
  exact ⟨r,q,hr,hq,by omega,by omega,rl,dk,cubic_factor_order (by omega)
    (phi ▸ dvd_mul_of_dvd_right qt _) nr⟩

/-- For each such pair r,q, the quotient may grow through q(6j+1).
There are arbitrarily large actual lower primes in the excluded progression. -/
theorem excluded_progression {r q : ℕ} (hr : r.Prime) (rl : 3<r) (hq : q.Prime)
    (ql : 3<q) (dk : K∣r-1) (ord : orderOf (r:ZMod q)=3) (B : ℕ) :
    ∃ p j : ℕ, B<p ∧ p.Prime ∧ p+1=(r-1)*(q*(6*j+1)) ∧
      ∀ a b : ℕ, 2≤a → 2≤b → p^a+2≠r^b := by
  let N := (r-1)*q
  have hn : N≠0 := Nat.mul_ne_zero (by omega) hq.ne_zero
  have d6 : 6∣N := dvd_mul_of_dvd_left ((by decide : 6∣K).trans dk) _
  have cN : (N-1).Coprime N := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hi]; simp
  have cop := (cN.coprime_dvd_right d6).mul_right cN
  obtain ⟨p,pl,hp,prog⟩ := Nat.forall_exists_prime_gt_and_modEq (max B N)
    (Nat.mul_ne_zero (by decide : 6≠0) hn) cop
  have e := lt_of_le_of_lt (le_max_right B N) pl
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show N-1≤p by omega)).mp prog.symm
  have split : p+1=(r-1)*(q*(6*j+1)) := by
    calc p+1 = N+(6*N)*j := by omega
         _ = (r-1)*(q*(6*j+1)) := by dsimp [N]; ring
  refine ⟨p,j,lt_of_le_of_lt (le_max_left B N) pl,hp,split,?_⟩
  intro a b ha hb gap
  have pk : K∣p+1 := split ▸ dvd_mul_of_dvd_left dk _
  have pmin := Nat.le_of_dvd (by omega : 0<p+1) pk
  have kbig : 100<K := by decide
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have d := order_factor_forces_quotient hp.pos hr.one_lt oa (by omega)
    (Nat.mul_pos hq.pos (by omega)) split (dvd_mul_right q _) Nat.prime_three
    (by decide) ((by decide : 3∣K).trans dk) (ord ▸ dvd_rfl) gap
  rcases Nat.prime_three.dvd_mul.mp d with l | l
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp l; omega
  · omega

end A113609.Quotient
