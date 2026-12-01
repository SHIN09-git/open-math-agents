import DecimalCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Exact weighted sums of periodic least residues. The outer weight and the
inner orbit use different moduli. A full cycle is evaluated just once. -/
namespace A113010Gap.FiveCycle
open Finset

def phase (q v r i : ℕ) : ℕ := ((r : ZMod q)*(v:ZMod q)^i).val

def series (p q v W r u n : ℕ) : ZMod p :=
  ∑ i ∈ range n, (u:ZMod p)*(W:ZMod p)^i*(phase q v r i:ZMod p)

private theorem phase_move {q v r r' k : ℕ} (hr : (r':ZMod q)=r*(v:ZMod q)^k) (i : ℕ) :
    phase q v r (k+i)=phase q v r' i := by
  simp only [phase,hr,pow_add,mul_assoc]

theorem series_add {p q v W r u k r' u' : ℕ}
    (hr : (r':ZMod q)=r*(v:ZMod q)^k) (hu : (u':ZMod p)=u*(W:ZMod p)^k) (n : ℕ) :
    series p q v W r u (k+n) = series p q v W r u k + series p q v W r' u' n := by
  unfold series
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [phase_move hr,hu,pow_add]
  ring

private theorem cycle_add {p q v W T : ℕ} (hv : (v:ZMod q)^T=1)
    (r u n : ℕ) : series p q v W r u (T+n) =
      series p q v W r u T + (W:ZMod p)^T*series p q v W r u n := by
  unfold series
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [phase_move (r':=r) (by simp [hv]),pow_add]
  ring

theorem cycles {p q v W T : ℕ} (hv : (v:ZMod q)^T=1) (r u c n : ℕ) :
    let t := (W:ZMod p)^T
    (t-1)*series p q v W r u (T*c+n) =
      (t^c-1)*series p q v W r u T + (t-1)*t^c*series p q v W r u n := by
  dsimp only
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show T*(c+1)+n=T+(T*c+n) by ring,cycle_add hv,pow_succ]
    linear_combination (W:ZMod p)^T * ih

/-- Divide the interval in halves so the checker uses logarithmic recursion depth. -/
def block (p q v W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, r, u => if n=0 then 0 else (u*r)%p
  | d+1, n, r, u =>
    if n≤1 then (if n=0 then 0 else u*r%p)
    else
      let k := n/2
      let r' := r*Certificate.powerMod v q (d+1) k % q
      let u' := u*Certificate.powerMod W p (d+1) k % p
      (block p q v W d k r u + block p q v W d (n-k) r' u')%p

private theorem short {p q v W r u n : ℕ} (hr : r<q) (hn : n≤1) :
    ((if n=0 then 0 else (u*r)%p : ℕ):ZMod p) = series p q v W r u n := by
  interval_cases n <;> simp [series,phase,ZMod.val_natCast_of_lt hr,ZMod.natCast_mod]

private theorem moved {q v r k d : ℕ} (hk : k<2^d) :
    ((r*Certificate.powerMod v q d k%q:ℕ):ZMod q)=r*(v:ZMod q)^k := by
  rw [ZMod.natCast_mod,Nat.cast_mul,Certificate.powerMod_eq _ _ _ _ hk,ZMod.natCast_mod,Nat.cast_pow]

theorem block_spec {p q v W : ℕ} (d n r u : ℕ) (hr : r<q) (hn : n≤2^d) :
    (block p q v W d n r u:ZMod p)=series p q v W r u n := by
  induction d generalizing n r u with
  | zero =>
    apply short hr
    simpa using hn
  | succ d ih =>
    by_cases h1 : n≤1
    · simpa only [block,if_pos h1] using short (p:=p) (v:=v) (W:=W) (u:=u) hr h1
    · have hl : n/2<2^(d+1) := by omega
      have hh : n/2≤2^d ∧ n-n/2≤2^d := by rw [pow_succ] at hn; omega
      simp only [block,if_neg h1,ZMod.natCast_mod,Nat.cast_add]
      rw [ih _ _ _ hr hh.1,ih _ _ _ (Nat.mod_lt _ (by omega)) hh.2]
      have h := series_add (p:=p) (q:=q) (v:=v) (W:=W) (r:=r) (u:=u)
        (moved (r:=r) hl) (moved (r:=u) hl) (n-n/2)
      rw [show n/2+(n-n/2)=n by omega] at h
      exact h.symm

end A113010Gap.FiveCycle
