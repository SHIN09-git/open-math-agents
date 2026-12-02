import WitnessPrimes
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Squarefree

/-! Explicit two- and three-torsion in the actual ideal class group of
ℤ[√(-2P)]. The ideals below have principal powers, but are not principal. -/
namespace A113609.Quotient
open scoped nonZeroDivisors
abbrev WitnessOrder := Zsqrtd (-(2*(P:ℤ)))
private abbrev S := WitnessOrder

theorem witness_radicand : Squarefree (2*P) ∧ (-(2*(P:ℤ)))%4=2 := by
  refine ⟨(Nat.squarefree_mul (by decide +kernel : Nat.Coprime 2 P)).mpr ⟨?_,?_⟩,by decide +kernel⟩
  · exact (Nat.prime_iff.mp Nat.prime_two).squarefree
  · exact (Nat.prime_iff.mp witness_primes.2.1).squarefree

instance witnessOrderDomain : IsDomain WitnessOrder := by
  let : NoZeroDivisors S := ⟨by
    intro a b h
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at e
    exact (mul_eq_zero.mp e).imp (Zsqrtd.norm_eq_zero_iff (by decide +kernel) a).mp
      (Zsqrtd.norm_eq_zero_iff (by decide +kernel) b).mp⟩
  exact NoZeroDivisors.to_isDomain _

private def beta : S := ⟨2,1⟩
private def alpha : S := ⟨2-(P:ℤ),2⟩
private def abar : S := ⟨2-(P:ℤ),-2⟩
private def bbar : S := ⟨2,-1⟩
private def point (j : ℕ) : S := ((R:ℤ)^j : ℤ)
private def pair (x : S) : Ideal S := Ideal.span {x}+Ideal.span {beta}

private theorem pair_mem (x : S) : x∈pair x ∧ beta∈pair x := by
  unfold pair
  rw [Ideal.add_eq_sup]
  exact ⟨(show Ideal.span {x}≤Ideal.span {x}⊔Ideal.span {beta} from le_sup_left)
    (Ideal.subset_span (by simp)),(show Ideal.span {beta}≤Ideal.span {x}⊔Ideal.span {beta}
    from le_sup_right) (Ideal.subset_span (by simp))⟩

private theorem square_ideal : pair (point 3)^2=Ideal.span {alpha} := by
  apply le_antisymm
  · simp only [pair,pow_two,mul_add,add_mul,Ideal.span_singleton_mul_span_singleton]
    simp only [Ideal.add_eq_sup,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    repeat' apply And.intro
    all_goals first | exact ⟨abar,by decide +kernel⟩ | exact ⟨bbar,by decide +kernel⟩ |
      exact ⟨2,by decide +kernel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    let x := point 3
    let I := pair x
    let z : S := ⟨((P:ℤ)-1)/2,1⟩
    have e : alpha=x^2+z*beta^2 := by decide +kernel
    rw [e]
    exact (I^2).add_mem (Ideal.pow_mem_pow (pair_mem x).1 _)
      ((I^2).mul_mem_left z (Ideal.pow_mem_pow (pair_mem x).2 _))

private theorem cube_ideal : pair (point 2)^3=Ideal.span {alpha} := by
  apply le_antisymm
  · simp only [pair,pow_succ,pow_zero,one_mul,mul_add,add_mul,Ideal.span_singleton_mul_span_singleton]
    simp only [Ideal.add_eq_sup,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    repeat' apply And.intro
    all_goals first | exact ⟨abar,by decide +kernel⟩ | exact ⟨point 1*bbar,by decide +kernel⟩ |
      exact ⟨2*point 2,by decide +kernel⟩ | exact ⟨2*beta,by decide +kernel⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    let x := point 2
    let I := pair x
    let u := Int.gcdA (8-(R:ℤ)^3) (2*(R:ℤ)^2)
    let v := Int.gcdB (8-(R:ℤ)^3) (2*(R:ℤ)^2)
    have e : alpha=(u:S)*(x^3+beta^3)+(v:S)*(beta^2*x) := by decide +kernel
    have mixed : beta^2*x∈I^3 := by
      rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (pair_mem x).2 2) (pair_mem x).1
    rw [e]
    exact (I^3).add_mem ((I^3).mul_mem_left _ ((I^3).add_mem
      (Ideal.pow_mem_pow (pair_mem x).1 _) (Ideal.pow_mem_pow (pair_mem x).2 _)))
      ((I^3).mul_mem_left _ mixed)

private theorem imag_zero {z : S} (h : z.norm<2*(P:ℤ)) : z.im=0 := by
  by_contra ne
  have s : 1≤z.im*z.im := by have := sq_pos_of_ne_zero ne; nlinarith
  have v := mul_le_mul_of_nonneg_left s (by decide +kernel : (0:ℤ)≤2*(P:ℤ))
  change z.re*z.re-(-(2*(P:ℤ)))*z.im*z.im < 2*(P:ℤ) at h
  nlinarith only [h,v,sq_nonneg z.re]

private theorem not_principal {I : Ideal S} {n : ℕ} {v : ℤ} (hn : n≠0)
    (vp : 0≤v) (small : v<2*(P:ℤ)) (an : alpha.norm=v^n)
    (eq : I^n=Ideal.span {alpha}) : ¬I.IsPrincipal := by
  intro principal
  obtain ⟨z,hz⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ I principal
  change I=Ideal.span {z} at hz
  rw [hz,Ideal.span_singleton_pow] at eq
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp eq
  have un := (Zsqrtd.norm_eq_one_iff' (by decide +kernel : -(2*(P:ℤ))≤0) (u:S)).mpr u.isUnit
  have zn : z.norm^n=v^n := by
    have f := congrArg Zsqrtd.norm hu
    rw [Zsqrtd.norm_mul,un,mul_one,an] at f
    change Zsqrtd.normMonoidHom (z^n)=v^n at f
    rw [map_pow] at f
    exact f
  have nv := (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide +kernel) z) vp hn).mp zn
  have iz := imag_zero (nv ▸ small)
  have iu := imag_zero (z:=(u:S)) (un ▸ (by decide +kernel : (1:ℤ)<2*(P:ℤ)))
  have rz : z=(z.re:ℤ) := Zsqrtd.ext (by simp) (by simpa using iz)
  have ru : (u:S)=((u:S).re:ℤ) := Zsqrtd.ext (by simp) (by simpa using iu)
  rw [rz,ru,←Int.cast_pow,←Int.cast_mul] at hu
  have h := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.im_intCast] at h
  exact (by decide : (0:ℤ)≠2) h

/-- A nonprincipal integral ideal with a nonzero principal prime-th power
gives a class of exactly that prime order, even without using unique factorization. -/
private theorem torsion {A : Type*} [CommRing A] [IsDomain A] {I : Ideal A} {n : ℕ} {x : A}
    (hn : n.Prime) (hx : x≠0) (pow : I^n=Ideal.span {x}) (non : ¬I.IsPrincipal) :
    ∃ g : ClassGroup A, orderOf g=n := by
  let F := FractionRing A
  let J := (I : FractionalIdeal A⁰ F)
  have mapNe : algebraMap A F x≠0 := fun h => hx ((IsFractionRing.injective A F)
    (by simpa only [map_zero] using h))
  let V := toPrincipalIdeal A F (Units.mk0 _ mapNe)
  have root : J^n=V.val := by
    change (I : FractionalIdeal A⁰ F)^n=_
    rw [←FractionalIdeal.coeIdeal_pow,pow,FractionalIdeal.coeIdeal_span_singleton]
    simp [V]
  have unitJ : IsUnit J := (isUnit_pow_iff hn.ne_zero).mp (root ▸ V.isUnit)
  let W := unitJ.unit
  have wi : W.val=(I : FractionalIdeal A⁰ F) := unitJ.unit_spec
  let g := ClassGroup.mk F W
  refine ⟨g,?_⟩
  have test {U : (FractionalIdeal A⁰ F)ˣ} {L : Ideal A}
      (e : U.val=(L : FractionalIdeal A⁰ F)) : ClassGroup.mk F U=1 ↔ L.IsPrincipal := by
    rw [ClassGroup.mk_eq_one_iff]
    change ((U.val : FractionalIdeal A⁰ F) : Submodule A F).IsPrincipal ↔ _
    rw [e]
    exact IsFractionRing.coeSubmodule_isPrincipal A F
  have gn : g^n=1 := by
    change (ClassGroup.mk F W)^n=1
    rw [←map_pow]
    exact (test (L:=I^n) (by rw [Units.val_pow_eq_pow_val,wi,FractionalIdeal.coeIdeal_pow])).mpr
      (pow ▸ ⟨x,rfl⟩)
  have ne : g≠1 := fun e => non ((test wi).mp e)
  have : Fact n.Prime := ⟨hn⟩
  exact orderOf_eq_prime gn ne

theorem witness_class_torsion : (∃ g : ClassGroup WitnessOrder, orderOf g=2) ∧
    (∃ g : ClassGroup WitnessOrder, orderOf g=3) := by
  have hh : alpha≠0 := by decide +kernel
  exact ⟨torsion Nat.prime_two hh square_ideal (not_principal (v:=(R:ℤ)^3) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) square_ideal),
    torsion Nat.prime_three hh cube_ideal (not_principal (v:=(R:ℤ)^2) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cube_ideal)⟩

theorem witness_order_six : ∃ g : ClassGroup WitnessOrder, orderOf g=6 := by
  obtain ⟨⟨g,hg⟩,⟨f,hf⟩⟩ := witness_class_torsion
  refine ⟨g*f,?_⟩
  rw [(Commute.all g f).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hg,hf]; decide),hg,hf]

theorem witness_class_number : 6∣Nat.card (ClassGroup WitnessOrder) := by
  obtain ⟨g,hg⟩ := witness_order_six
  exact hg ▸ orderOf_dvd_natCard g

end A113609.Quotient
