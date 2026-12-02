import MirrorBases
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Tests using the actual neighbours and the size of their finite quadratic sieve. -/
namespace A113609.Mirror
open Real

private theorem local_equation {p r a b : ℕ} (q : ℕ) (gap : p^a+2=r^b) :
    (p:ZMod q)^a+2=(r:ZMod q)^b := by
  exact_mod_cast congrArg (fun n : ℕ => (n:ZMod q)) gap

theorem upper_neighbor_power {p r a b q : ℕ} (rq : r ≡ 1 [MOD q]) (oa : Odd a)
    (gap : p^a+2=r^b) : (-(p:ZMod q))^a=1 := by
  have g := local_equation q gap
  have eq : (r:ZMod q)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr rq
  rw [eq,one_pow] at g
  rw [oa.neg_pow]
  linear_combination -g

theorem lower_neighbor_power {p r a b q : ℕ} (dp : q∣p+1) (oa : Odd a)
    (gap : p^a+2=r^b) : (r:ZMod q)^b=1 := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr dp)
  push_cast at h
  have neg := eq_neg_of_add_eq_zero_left h
  rw [←local_equation q gap,neg,oa.neg_one_pow]
  ring

private theorem square_if_odd_power {G : Type*} [Monoid G] {x : G} {a : ℕ}
    (oa : Odd a) (h : x^a=1) : IsSquare x := by
  obtain ⟨j,hj⟩ := oa
  refine ⟨x^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=a+1 by omega,pow_succ,h,one_mul]

/-- One nonsquare witness q dividing r−1 excludes the whole pair. -/
theorem excluded_by_nonsquare {p r a b q : ℕ} (rq : r ≡ 1 [MOD q])
    (oa : Odd a) (hn : ¬IsSquare (-(p:ZMod q))) : p^a+2≠r^b := by
  intro gap
  exact hn (square_if_odd_power oa (upper_neighbor_power rq oa gap))

/-- Both multiplicative orders must be coprime and have explicit logarithmic bounds. -/
theorem order_bounds (paper : PaperTwoLogs) {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pl : 100≤p) (rl : 100≤r) (ha : 2≤a) (hb : 2≤b) (gap : p^a+2=r^b) :
    let u := orderOf (-(p:ZMod (r-1)))
    let v := orderOf (r:ZMod (p+1))
    u∣a ∧ v∣b ∧ u.Coprime v ∧ (u:ℝ)<2521*log r ∧ (v:ℝ)<2521*log p := by
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  have rq : r ≡ 1 [MOD r-1] := ((Nat.modEq_iff_dvd' hr.one_le).mpr dvd_rfl).symm
  have da := orderOf_dvd_of_pow_eq_one (upper_neighbor_power rq oa gap)
  have db := orderOf_dvd_of_pow_eq_one (lower_neighbor_power (dvd_rfl : p+1∣p+1) oa gap)
  have h := exponent_bounds paper hp hr pl rl (by omega) (by omega) gap
  have cp := (GeneralGap.exponents_coprime hp.pos (by omega) gap).coprime_dvd_left da
  exact ⟨da,db,cp.coprime_dvd_right db,
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (by omega : 0<a) da) h.1,
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (by omega : 0<b) db) h.2⟩

/-- Exactly half the nonzero residues in an odd prime field are squares. -/
theorem square_unit_count (q : ℕ) [hq : Fact q.Prime] (odd : Odd q) :
    Nat.card (powMonoidHom 2 : (ZMod q)ˣ →* (ZMod q)ˣ).range=(q-1)/2 := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hq.out]
  have h2 : 2∣q-1 := by obtain ⟨j,hj⟩ := odd; omega
  rw [Nat.gcd_eq_right h2]

private theorem prime_blocks (n k : ℕ) :
    ∃ S : Finset ℕ, (∀ q∈S, q.Prime ∧ k≤q) ∧
      (n:ℝ)/2 ≤ ∑ q ∈ S, (1/(q:ℝ)) := by
  induction n generalizing k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    let stop := 4^(k.primesBelow.card+1)+1
    let A := stop.primesBelow \ k.primesBelow
    have hA : ∀ q∈A, q.Prime ∧ k≤q ∧ q<stop := by
      intro q hq
      obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hq
      have h := Nat.mem_primesBelow.mp hin
      have hge : k≤q := by
        by_contra! hn
        apply hout
        exact Nat.mem_primesBelow.mpr (by aesop)
      exact ⟨by aesop, hge, by aesop⟩
    have weight : (1:ℝ)/2≤∑ q ∈ A, (1/(q:ℝ)) := one_half_le_sum_primes_ge_one_div k
    obtain ⟨B,hB,wt⟩ := ih (max k stop)
    have dis : Disjoint A B := Finset.disjoint_left.mpr (by
      intro q qa qb
      have lt := (hA q qa).2.2
      have ge := (le_max_right k stop).trans (hB q qb).2
      omega)
    refine ⟨A∪B,?_,?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact ⟨(hA q h).1,(hA q h).2.1⟩
      · exact ⟨(hB q h).1,(le_max_left _ _).trans (hB q h).2⟩
    · rw [Finset.sum_union dis]
      push_cast
      linarith

/-- The finite CRT survival fractions can be made arbitrarily small using
only fresh primes above the given cutoff. -/
theorem sieve_product (n k : ℕ) (hk : 3≤k) :
    ∃ S : Finset ℕ, (∀ q∈S, q.Prime ∧ k≤q) ∧
      ∏ q ∈ S, (1-1/(2*((q:ℝ)-1))) ≤ exp (-(n:ℝ)/4) := by
  obtain ⟨S,hS,mass⟩ := prime_blocks n k
  refine ⟨S,hS,?_⟩
  have tail : (n:ℝ)/4 ≤ ∑ q ∈ S, 1/(2*((q:ℝ)-1)) := by
    have bigger := Finset.sum_le_sum (s:=S) (f:=fun q : ℕ => (1/2:ℝ)*(1/(q:ℝ)))
      (g:=fun q : ℕ => 1/(2*((q:ℝ)-1))) (by
        intro q hq
        have ge : (3:ℝ)≤q := by exact_mod_cast hk.trans (hS q hq).2
        rw [show (1/2:ℝ)*(1/(q:ℝ))=1/(2*(q:ℝ)) by ring]
        apply one_div_le_one_div_of_le (by linarith)
        linarith)
    rw [← Finset.mul_sum] at bigger
    linarith
  calc ∏ q ∈ S, (1-1/(2*((q:ℝ)-1)))
      ≤ ∏ q ∈ S, exp (-(1/(2*((q:ℝ)-1)))) := by
        apply Finset.prod_le_prod
        · intro q hq
          have ge : (3:ℝ)≤q := by exact_mod_cast hk.trans (hS q hq).2
          have : 1/(2*((q:ℝ)-1))≤1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        · exact fun q _ => one_sub_le_exp_neg _
    _ = exp (-(∑ q ∈ S, 1/(2*((q:ℝ)-1)))) := by rw [← exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := exp_le_exp.mpr (by linarith)


open Filter Topology

/-- The proportion of ordered prime pairs in the two progressions up to X
that pass every quadratic test coming from r−1. -/
noncomputable def survivorFraction (X : ℕ) : ℝ := by
  classical
  let P := (X+1).primesBelow.filter fun p => p ≡ K-1 [MOD K]
  let R := (X+1).primesBelow.filter fun r => r ≡ 1 [MOD K]
  let pairs := P ×ˢ R
  exact ((pairs.filter fun z => ∀ q : ℕ, q.Prime → q∣z.2-1 →
    IsSquare (-(z.1:ZMod q))).card:ℝ)/pairs.card

/-- Finite-modulus prime counting input. The prime number theorem in
arithmetic progressions and CRT give this upper bound for each fixed S. -/
def FinitePrimeCountBound : Prop := ∀ S : Finset ℕ, (∀ q∈S, q.Prime ∧ K<q) →
    ∀ d : ℝ, 0<d → ∀ᶠ X in atTop, survivorFraction X ≤
      (∏ q ∈ S, (1-1/(2*((q:ℝ)-1))))+d

theorem survivor_density_zero (distribution : FinitePrimeCountBound) :
    Tendsto survivorFraction atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨n,hn⟩ := exists_nat_gt (-4*log (e/2))
  obtain ⟨S,hs,prod⟩ := sieve_product n (K+1) (by decide)
  have ex : exp (-(n:ℝ)/4)<e/2 := (lt_log_iff_exp_lt (by linarith)).mp (by linarith)
  have count := distribution S (fun q h => ⟨(hs q h).1,by have := (hs q h).2; omega⟩)
    (e/2) (by linarith)
  filter_upwards [count] with X hx
  have nonneg : 0 ≤ survivorFraction X := by unfold survivorFraction; positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
  linarith

end A113609.Mirror
