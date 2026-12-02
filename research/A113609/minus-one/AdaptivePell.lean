import MinusOneCover
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Auxiliary prime squares, the minimal Pell point, and modular exponent tests -/

namespace A113609.MinusOne

/-- A prime factor of b which divides p+1 must in fact divide p+1 twice. -/
theorem prime_square_of_upper {p r a b ell : ℕ} (hp : 0<p) (hr : 1<r) (ha : Odd a)
    (hb : 0<b) (hl : ell.Prime) (ho : Odd ell) (hd : ell∣b) (hplus : ell∣p+1)
    (gap : p^a+2=r^b) : ell^2 ∣ p+1 := by
  have : Fact ell.Prime := ⟨hl⟩
  have cop := GeneralGap.exponents_coprime hp ha.pos gap
  have hna : ¬ell∣a := by
    intro h
    exact hl.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h hd)
  have hnp : ¬ell∣p := by
    intro h
    exact hl.not_dvd_one ((Nat.dvd_add_right h).mp hplus)
  have add := padicValNat.pow_add_pow ho hplus hnp ha
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hna, add_zero] at add
  obtain ⟨s,hs⟩ := hd
  have spos : s≠0 := by rintro rfl; simp_all
  let z := r^s
  have hz : 1<z := one_lt_pow₀ hr spos
  have heq : z^ell=p^a+2 := by dsimp [z]; rw [←pow_mul, Nat.mul_comm s ell, ←hs, gap]
  have hw : ell∣p^a+1 := hplus.trans (by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow p 1)
  have hzmod : z ≡ 1 [MOD ell] := by
    have hf : z^ell ≡ z [MOD ell] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      push_cast; exact ZMod.pow_card _)
    have he : z^ell ≡ 1 [MOD ell] := by
      rw [heq, show p^a+2=(p^a+1)+1 by omega]
      simpa using (Nat.modEq_zero_iff_dvd.mpr hw).add_right 1
    exact hf.symm.trans he
  have dsub := (Nat.modEq_iff_dvd' hz.le).mp hzmod.symm
  have nz : ¬ell∣z := by
    intro h
    exact hl.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      (hzmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have sub := padicValNat.pow_sub_pow ho hz dsub nz (n:=ell) hl.ne_zero
  simp only [one_pow,padicValNat_self] at sub
  rw [heq, show p^a+2-1=p^a+1 by omega, add] at sub
  apply (padicValNat_dvd_iff_le (by omega : p+1≠0)).mpr
  have hlower := one_le_padicValNat_of_dvd (by omega : z-1≠0) dsub
  omega

/-- If p=t²−2, the first positive Pell point is (p+1,t). For every smaller
positive y, the putative square is strictly between two adjacent squares. -/
theorem pell_first_near_square {p t : ℤ} (ht : 2≤t) (h : p+2=t^2) :
    (p+1)^2-p*t^2=1 ∧ ∀ x y : ℤ, 0<x → 0<y → x^2-p*y^2=1 → t≤y := by
  constructor
  · rw [←h]; ring
  · intro x y hx hy hn
    by_contra! hyt
    have hsq : x^2=(t*y)^2-2*y^2+1 := by
      linear_combination hn + y^2*h
    have hlt : x^2 < (t*y)^2 := by nlinarith only [hsq, show 1≤y by omega, sq_nonneg (y-1)]
    have hty : 0<t*y := mul_pos (by omega) hy
    have hxy : x < t*y := by
      by_contra! hge
      have hmul := mul_self_le_mul_self hty.le hge
      nlinarith only [hmul,hlt]
    have hboundary : x ≤ t*y-1 := by omega
    have hmul := mul_self_le_mul_self hx.le hboundary
    have hpos := mul_pos hy (sub_pos.mpr hyt)
    nlinarith only [hsq,hmul,hpos]

/-- Repeated squaring used by the numeric certificates, with a proof for any monoid. -/
def binPow {G : Type*} [Monoid G] (x : G) (n : ℕ) : G := npowBinRec n x

theorem binPow_eq {G : Type*} [Monoid G] (x : G) (n : ℕ) : binPow x n = x^n := by
  change npowBinRecAuto n x = _
  rw [← npowRec_eq_npowBinRec]
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih => change npowRec n x * x = _; rw [pow_succ]; exact congrArg (· * x) ih

structure SieveRow where
  q : ℕ
  k : ℕ
  w : ℕ
  e : ℕ
  v : ℕ
  residues : List ℕ
  deriving DecidableEq

/-- Possible values of r^b: zero, followed by the k powers of w. -/
private def SieveRow.target (c : SieveRow) (i : ℕ) : ZMod c.q :=
  if i=0 then 0 else binPow (c.w : ZMod c.q) (i-1)

def SieveRow.Valid (c : SieveRow) (p ell : ℕ) : Prop :=
  let g : ZMod c.q := binPow (p : ZMod c.q) c.v
  c.q.Prime ∧ 0<c.k ∧ ell*c.k=c.q-1 ∧
  binPow (c.w : ZMod c.q) c.k=1 ∧
  (∀ i : Fin c.k, (0 < (i : ℕ)) → (binPow (c.w : ZMod c.q) (i : ℕ) ≠ 1)) ∧
  binPow (binPow (p : ZMod c.q) c.e) 2=1 ∧
  (c.v≠0 → binPow g ell=1 ∧ g≠1) ∧
  (∀ i : Fin (c.k+1), let z := c.target i.val - 2
    binPow z c.e=binPow (p : ZMod c.q) c.e →
      c.v≠0 ∧ ∃ u ∈ c.residues, u<ell ∧ binPow z c.v=binPow g u)

instance (c : SieveRow) (p ell : ℕ) : Decidable (c.Valid p ell) := by
  unfold SieveRow.Valid
  infer_instance

theorem residue_mem {c : SieveRow} {p ell r a b : ℕ} (hl : ell.Prime)
    (ok : c.Valid p ell) (ha : Odd a) (hd : ell∣b) (gap : p^a+2=r^b) :
    a%ell ∈ c.residues := by
  obtain ⟨hq,hk,hkq,hw,hprim,he,hg,table⟩ := ok
  have : Fact c.q.Prime := ⟨hq⟩
  have : Fact ell.Prime := ⟨hl⟩
  have : NeZero c.k := ⟨hk.ne'⟩
  simp only [binPow_eq] at hw hprim he hg table
  have root : IsPrimitiveRoot (c.w : ZMod c.q) c.k := IsPrimitiveRoot.mk_of_lt _ hk hw
    (fun j hj hlt => hprim ⟨j,hlt⟩ hj)
  have gq : (p : ZMod c.q)^a+2 = (r : ZMod c.q)^b := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod c.q)) gap
  obtain ⟨s,hs⟩ := hd
  have tgt : ∃ i : Fin (c.k+1), c.target i.val=(r : ZMod c.q)^b := by
    by_cases hz : (r : ZMod c.q)^b=0
    · exact ⟨⟨0,by omega⟩,by simp [SieveRow.target,hz]⟩
    · have rs : (r : ZMod c.q)^s≠0 := by
        intro z
        apply hz
        rw [hs,Nat.mul_comm,pow_mul,z,zero_pow hl.ne_zero]
      have hpow : ((r : ZMod c.q)^b)^c.k=1 := by
        calc
          _ = ((r : ZMod c.q)^s)^(c.q-1) := by rw [←hkq,hs,←pow_mul,←pow_mul]; congr 1; ring
          _ = 1 := ZMod.pow_card_sub_one_eq_one rs
      obtain ⟨j,hj,hjv⟩ := root.eq_pow_of_pow_eq_one hpow
      exact ⟨⟨j+1,by omega⟩,by simpa [SieveRow.target,binPow_eq] using hjv⟩
  obtain ⟨i,hi⟩ := tgt
  have htarget : c.target i.val - 2 = (p : ZMod c.q)^a := by rw [hi,←gq]; ring
  have commute (e : ℕ) : ((p : ZMod c.q)^a)^e=((p : ZMod c.q)^e)^a := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have par : (c.target i.val-2)^c.e=(p : ZMod c.q)^c.e := by
    rw [htarget,commute]
    obtain ⟨j,hj⟩ := ha
    rw [hj,pow_add,pow_mul,he,one_pow,one_mul,pow_one]
  obtain ⟨vne,u,hu,hult,huv⟩ := table i par
  obtain ⟨gpow,gne⟩ := hg vne
  let g := (p : ZMod c.q)^c.v
  have order : orderOf g=ell := orderOf_eq_prime gpow gne
  have fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨ell,hl.pos,gpow⟩
  rw [htarget,commute] at huv
  have hh := fin.pow_inj_mod.mp huv
  rw [order,Nat.mod_eq_of_lt hult] at hh
  exact hh ▸ hu

end A113609.MinusOne
