import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Sqrt

/-!
# Finite certificates for the largest prime in A067599

The square branch recovers the middle factor by division. The other branch
checks decimal intervals by bisection. ThreePrimeTail proves that each
candidate fixed point would be detected by the appropriate check.
-/

namespace A067599Three.Check

def below (n : ℕ) (f : ℕ → Bool) := (List.range n).all f

theorem use_below {n t : ℕ} {f : ℕ → Bool} (h : below n f = true) (ht : t < n) :
    f t = true := List.all_eq_true.mp h t (List.mem_range.mpr ht)

private theorem below_succ {n : ℕ} {f : ℕ → Bool} (h : below n f = true) (hf : f n = true) :
    below (n+1) f = true := by simp [below,List.range_succ] at h ⊢; exact ⟨h,hf⟩

private theorem below_zero (f : ℕ → Bool) : below 0 f = true := rfl

-- Each subproof is checked and sealed before the next interval is processed.
-- The leaves prove a closed Boolean equality by reflexivity in the kernel.
open Lean Meta in
private partial def tableBound (e : Expr) : MetaM Nat := do
  let v ← withTransparency .all (whnf e)
  if let some n ← getNatValue? v then return n
  if v.isAppOfArity ``Nat.succ 1 then return (← tableBound v.appArg!) + 1
  if v.isConstOf ``Nat.zero then return 0
  throwError "expected a closed natural number, found {v}"

open Lean Meta Elab Tactic in
private partial def certifyTable (depth : ℕ) (lhs : Expr) : MetaM Expr := do
  let truth := mkConst ``Bool.true
  let expected ← mkEq lhs truth
  let body ← match depth with
    | 0 => mkEqRefl truth
    | depth+1 => do
      let some check ← whnfUntil lhs ``below | throwError "expected a bounded check"
      let args := check.getAppArgs
      let test := args[1]!
      let count ← tableBound args[0]!
      let mut proof := mkApp (mkConst ``below_zero) test
      for index in [:count] do
        let i := mkNatLit index
        let leaf ← certifyTable depth (mkApp test i).headBeta
        proof := mkApp4 (mkConst ``below_succ) i test proof leaf
      return proof
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma (cache := false) [] expected body
  return mkConst name

open Lean Meta Elab Tactic in
elab "kernelTable " depth:num : tactic => liftMetaTactic fun goal => do
  let some (_, lhs, _) := (← goal.getType).eq? | throwError "expected a Boolean equality"
  goal.assign (← certifyTable depth.getNat lhs)
  return []

def segment (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let n := hi+1-lo
  below (n/128+1) fun b => below (min 128 (n-128*b)) fun j => f (lo+128*b+j)

theorem use_segment {lo hi r : ℕ} {f : ℕ → Bool} (h : segment lo hi f = true)
    (hl : lo ≤ r) (hu : r ≤ hi) : f r = true := by
  let t := r-lo
  have ht : t < hi+1-lo := by dsimp [t]; omega
  have hb : t/128 < (hi+1-lo)/128+1 := by omega
  have hj : t%128 < min 128 (hi+1-lo-128*(t/128)) := by omega
  have H := use_below (use_below h hb) hj
  have he : lo+128*(t/128)+t%128 = r := by dsimp [t]; omega
  simpa only [he] using H

def shortPlace (x : ℕ) : ℕ :=
  if x<10 then 10 else if x<100 then 100 else if x<1000 then 1000 else 10000

def squareMiss (a V r Q : ℕ) : Bool :=
  let A := 2*shortPlace a+a
  let den := 2^a*r^2-100*V
  let num := (100*A*Q+10)*V+10*r+2
  let q := num/den
  decide (¬(den*q = num ∧ 2 < q ∧ q < r ∧ Q/10 ≤ q ∧ q < Q))

def squareRow (i : ℕ) : Bool :=
  let a := i+1
  let A := 2*shortPlace a+a
  below 6 fun d =>
    let V := 10^(d+1)
    let hi := min (V-1) (((1000*A+122)*V/2^a).sqrt)
    segment (10^d) hi fun r => below 6 fun u => squareMiss a V r (10^(u+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem squares_checked : below 22 squareRow = true := by
  kernelTable 3

def rootMiss (m e z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, lo, hi =>
    if hi < lo ∨ 10*lo+z < m*lo^e ∨ m*hi^e < 10*hi+z then true else
      let t := (lo+hi)/2
      if m*t^e < 10*t+z then rootMiss m e z fuel (t+1) hi
      else if 10*t+z < m*t^e then rootMiss m e z fuel lo (t-1)
      else false

def nonlinearDigits (p q i j k : ℕ) : Bool :=
  let m := p^(i+1)*q^(j+1)
  let C := ((p*shortPlace (i+1)+(i+1))*shortPlace q+q)*shortPlace (j+1)+(j+1)
  let cap := if k=1 then 222222 else 999
  below 6 fun d =>
    let V := 10^(d+1)
    rootMiss m (k+1) (10*C*V+(k+1)) 20 (max (q+1) (10^d)) (min (V-1) cap)

def candidate (v : ℕ) : Bool :=
  decide (v=2 ∨ v=3 ∨ v=5 ∨ (v%2≠0 ∧ v%3≠0 ∧ v%5≠0))

theorem candidate_of_prime {v : ℕ} (hp : v.Prime) : candidate v = true := by
  have cop {s : ℕ} (hs : 2 ≤ s) (hn : v ≠ s) : v%s ≠ 0 := by
    intro h
    exact hn ((Nat.dvd_prime_two_le hp hs).mp (Nat.dvd_of_mod_eq_zero h)).symm
  apply decide_eq_true
  by_cases h₂ : v=2
  · exact Or.inl h₂
  by_cases h₃ : v=3
  · exact Or.inr (Or.inl h₃)
  by_cases h₅ : v=5
  · exact Or.inr (Or.inr (Or.inl h₅))
  exact Or.inr (Or.inr (Or.inr ⟨cop (by decide) h₂,cop (by decide) h₃,cop (by decide) h₅⟩))

def scanQ (p i j k bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, q =>
    if bound < p^i*q^j*(q+1)^k then true else
      (if candidate q then nonlinearDigits p q i j k else true) && scanQ p i j k bound fuel (q+1)

theorem scan_use {p i j k bound q : ℕ} (hq : q.Prime) (fit : p^i*q^j*(q+1)^k ≤ bound)
    (fuel lo : ℕ) (hl : lo ≤ q) (hu : q < lo+fuel) (ok : scanQ p i j k bound fuel lo = true) :
    nonlinearDigits p q i j k = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ f ih =>
    have low : p^i*lo^j*(lo+1)^k ≤ bound :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl j))
        (Nat.pow_le_pow_left (by omega : lo+1 ≤ q+1) k)).trans fit
    simp only [scanQ,if_neg (Nat.not_lt.mpr low),Bool.and_eq_true] at ok
    rcases hl.eq_or_lt with rfl | hh
    · simpa [candidate_of_prime hq] using ok.1
    · exact ih (lo+1) hh (by omega) ok.2

def nonlinearAt (p k i : ℕ) : Bool :=
  if p<2 ∨ candidate p=false ∨ k=0 ∨ (k=1 ∧ p≠2) ∨ 111111*(i+1) < p^i then true else
    below 13 fun j =>
      let bound := 111111*(i+1)*(j+1)*(k+1)
      if (k=1 ∧ j=0) ∨ bound < p^i*(p+1)^j*(p+2)^k then true else
        scanQ p i j k bound 2000 (p+1)

def grid (start stride blocks : ℕ) : Bool :=
  below 9 fun k => below blocks fun b => below 22 fun i => below stride fun t =>
    nonlinearAt (start+stride*b+t) k i

end A067599Three.Check
