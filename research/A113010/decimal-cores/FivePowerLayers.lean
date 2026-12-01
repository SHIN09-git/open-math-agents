import PowerMiddle
import FiveCycleSum

/-! Base-five layers of a pure power along consecutive decimal columns. -/
namespace A113010Gap.FiveLayers
open Finset PowerMiddle FiveCycle

private theorem phase_of_two {q v r e k i : ℕ} (hv : (2:ZMod q)*v=1)
    (hr : (r:ZMod q)=(2:ZMod q)^(e-k)) (hi : k+i≤e) :
    phase q v r i=(2:ℕ)^(e-(k+i))%q := by
  rw [phase,← ZMod.val_natCast q ((2:ℕ)^(e-(k+i)))]
  apply congrArg ZMod.val
  rw [Nat.cast_pow,Nat.cast_ofNat,hr,show e-k=e-(k+i)+i by omega,pow_add,mul_assoc,← mul_pow,hv,one_pow,mul_one]

theorem layer_as_series {p q v W r u e l b H : ℕ}
    (hv : (2:ZMod q)*v=1) (hr : (r:ZMod q)=(2:ZMod q)^(e-(l+1)))
    (hu : (u:ZMod p)=(W:ZMod p)^(l+1)) (hq : q=5^H) (hl : H≤l+1) (he : b≤e) :
    weighted (W:ZMod p) (fun j => remFive e j%q) l b = series p q v W r u (b-l) := by
  unfold weighted series
  rw [sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  have hi' : (l+1)+i≤e := by omega
  have hd : q ∣ 5^(l+1+i) := hq ▸ pow_dvd_pow 5 (by omega)
  change (W:ZMod p)^(l+i+1)*((((2:ℕ)^(e-(l+i+1))%5^(l+i+1))%q:ℕ):ZMod p) =
    (u:ZMod p)*(W:ZMod p)^i*(phase q v r i:ZMod p)
  rw [show l+i+1=(l+1)+i by omega,phase_of_two hv hr hi',Nat.mod_mod_of_dvd _ hd,
    pow_add,← hu]

theorem split_layer {p : ℕ} (w : ZMod p) (f : ℕ → ℕ) (q l b : ℕ) :
    weighted w f l b = weighted w (fun j => f j%q) l b +
      (q:ZMod p)*weighted w (fun j => f j/q) l b := by
  unfold weighted
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := congrArg (fun n : ℕ => (n:ZMod p)) (Nat.mod_add_div (f (i+1)) q)
  push_cast at h
  calc
    _ = w^(i+1)*(((f (i+1)%q:ℕ):ZMod p)+(q:ZMod p)*((f (i+1)/q:ℕ):ZMod p)) := by rw [h]
    _ = _ := by ring

end A113010Gap.FiveLayers
