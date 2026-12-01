import Two411PrimeMiddle

/-! Resolving each decimal carry of a pure power of two into a geometric term
and a least residue modulo a power of five. -/
namespace A113010Gap.PowerMiddle
open BinomialCarries Two411.PrimeCarry Finset

def remFive (e j : ℕ) := (2:ℕ)^(e-j) % 5^j

theorem pure_suffix {e j : ℕ} (hj : j≤e) : (2:ℕ)^e%10^j = 2^j*remFive e j := by
  have he : (2:ℕ)^e=2^j*2^(e-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [he,show (10:ℕ)^j=2^j*5^j by rw [← mul_pow]; rfl,Nat.mul_mod_mul_left]
  rfl

def weighted {p : ℕ} (w : ZMod p) (f : ℕ → ℕ) (a b : ℕ) : ZMod p :=
  ∑ i ∈ Ico a b, w^(i+1)*(f (i+1):ZMod p)

theorem cast_power_cert {p b e d z : ℕ} (he : e<2^d)
    (hc : Certificate.powerMod b p d e=z) : (b:ZMod p)^e=(z:ZMod p) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod (b^e) p, ← Certificate.powerMod_eq b p d e he,hc]

theorem cast_residue {p x z : ℕ} (h : x%p=z) : (x:ZMod p)=(z:ZMod p) := by
  rw [← ZMod.natCast_mod x p,h]

private theorem weight_column {p c r d j : ℕ} {u w : ZMod p}
    (hu : u*10=1) (hw : u*2=w) (hc : 10^j*c+2^j*r ≡ d [MOD p]) :
    (c:ZMod p)+w^j*r=u^j*d := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  push_cast at h
  rw [← h,mul_add,← mul_assoc,← mul_pow,hu,one_pow,one_mul,← mul_assoc,← mul_pow,hw]

private theorem column_source {a d p e j : ℕ} (hp : p.Prime) (hn : (10*a+d)^p=(2:ℕ)^e)
    (he : j≤e) (hj : 0<j) :
    10^j*carry a d p j+2^j*remFive e j ≡ (if j≤p then d else 2^e) [MOD p] := by
  rw [← pure_suffix he]
  split
  next h =>
    rw [← hn]
    exact boundary_mod hp hj h
  next h =>
    rw [after_coefficients (by omega),hn,add_comm,Nat.mod_add_div]

private theorem geometric {p : ℕ} {u : ZMod p} (hu : u*10=1) {a b : ℕ} (hab : a≤b) :
    9*(∑ i ∈ Ico a b, u^(i+1))=u^a-u^b := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have step : u^(i+1)*10=u^i := by rw [pow_succ,mul_assoc,hu,mul_one]
    rw [sum_Ico_succ_top hi,mul_add,ih]
    linear_combination step

private theorem segment {p a d e l h : ℕ} {u w z : ZMod p}
    (hu : u*10=1) (hlh : l≤h)
    (hc : ∀ i ∈ Ico l h, (carry a d p (i+1):ZMod p)+w^(i+1)*(remFive e (i+1):ZMod p)=u^(i+1)*z) :
    9*((intervalCarry a d p l h:ZMod p)+weighted w (remFive e) l h)=(u^l-u^h)*z := by
  unfold intervalCarry weighted
  push_cast
  rw [← sum_add_distrib, sum_congr rfl hc, ← sum_mul, ← mul_assoc, geometric hu hlh]

/-- The original middle interval crosses the last raw binomial coefficient. -/
theorem full_geometric {a d p e l h : ℕ} {u w : ZMod p}
    (hp : p.Prime) (hn : (10*a+d)^p=(2:ℕ)^e) (hu : u*10=1) (hw : u*2=w)
    (hl : l≤p) (hh : p≤h) (he : h≤e) :
    9*((intervalCarry a d p l h:ZMod p)+weighted w (remFive e) l h)
      =(u^l-u^p)*(d:ZMod p)+(u^p-u^h)*((2:ZMod p)^e) := by
  have low := segment (a:=a) (d:=d) (p:=p) (e:=e) (l:=l) (h:=p) (z:=(d:ZMod p)) (w:=w) hu hl (by
    intro i hi
    have bounds := mem_Ico.mp hi
    have hcol := column_source (j:=i+1) hp hn (by omega) (Nat.succ_pos i)
    rw [if_pos (show i+1≤p by omega)] at hcol
    exact weight_column hu hw hcol)
  have high := segment (a:=a) (d:=d) (p:=p) (e:=e) (l:=p) (h:=h) (z:=(2:ZMod p)^e) (w:=w) hu hh (by
    intro i hi
    have bounds := mem_Ico.mp hi
    have hcol := column_source (j:=i+1) hp hn (by omega) (Nat.succ_pos i)
    rw [if_neg (show ¬i+1≤p by omega)] at hcol
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using weight_column hu hw hcol)
  have c : intervalCarry a d p l p + intervalCarry a d p p h = intervalCarry a d p l h :=
    sum_Ico_consecutive _ hl hh
  have r : weighted w (remFive e) l p + weighted w (remFive e) p h = weighted w (remFive e) l h :=
    sum_Ico_consecutive _ hl hh
  rw [← c,Nat.cast_add,← r,← low,← high]
  ring

end A113010Gap.PowerMiddle
