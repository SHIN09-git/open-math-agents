import Two411MiddleFive
import Two411CycleNumbers
import FivePowerLayers

/-! Combining the complete low layer of all the middle columns with the decimal carry test. -/
namespace A113010Gap.Two411.MiddleFive
open PowerMiddle FiveLayers FiveOrbit PrimeCarry

set_option maxRecDepth 12000
set_option exponentiation.threshold 6000
local notation "lastCol" => coreLength-1024

def lowEight : K := weighted (weight:K) (fun j => remFive s j%390625) 4096 lastCol
def higher : K := weighted (weight:K) (fun j => remFive s j/390625) 4096 lastCol

theorem whole_low_eight : lowEight=24290874223849 := by
  have hi : (initialPhase:ZMod modulus)=(2:ZMod modulus)^(s-(4096+1)) :=
    (cast_power_cert (b:=2) (p:=modulus) (e:=s-(4096+1)) (d:=1358) (z:=370111)
      (by decide +kernel) (by decide +kernel)).symm
  have hw : (initialWeight:K)=(weightStep:K)^(4096+1) :=
    (cast_power_cert (b:=weightStep) (p:=factor) (e:=4096+1) (d:=13) (z:=20480503304229)
      (by decide +kernel) (by decide +kernel)).symm
  have h := layer_as_series (p:=factor) (q:=modulus) (v:=halfMod) (W:=weightStep)
    (r:=initialPhase) (u:=initialWeight) (e:=s) (l:=4096) (b:=lastCol) (H:=8)
    (by decide +kernel) hi hw (by decide +kernel) (by decide) (by decide +kernel)
  exact h.trans total_series

private theorem subtract_part {m x h u z c t : K} (ha : m+x=c) (hs : x=u+z*h)
    (ht : c-u=t) : m+z*h=t := by rw [← ht,← ha,hs]; ring

theorem higher_checksum : (midCarry:K)+390625*higher=18122959417941 := by
  have hs : allFive=lowEight+390625*higher := split_layer (weight:K) (remFive s) 390625 4096 lastCol
  rw [whole_low_eight] at hs
  exact subtract_part whole_checksum hs (by decide +kernel)

private theorem affine_target {m h z t a b inv : K} (he : m+z*h=t)
    (hu : a+z*b=t) (hi : inv*z=1) : m=a ↔ h=b := by
  constructor
  · intro hm
    rw [hm,← hu] at he
    have hmul := add_left_cancel he
    exact calc h = inv*(z*h) := by rw [← mul_assoc,hi,one_mul]
               _ = inv*(z*b) := by rw [hmul]
               _ = b := by rw [← mul_assoc,hi,one_mul]
  · intro hh
    rw [hh,← hu] at he
    exact add_right_cancel he

theorem original_target_iff : midCarry ≡ 13669323718305 [MOD factor] ↔ higher=13985080085351 := by
  have h := affine_target (m:=(midCarry:K)) (h:=higher) (z:=390625) (t:=18122959417941)
    (a:=13669323718305) (b:=13985080085351) (inv:=18544770819774)
    higher_checksum (by decide +kernel) (by decide +kernel)
  exact (ZMod.natCast_eq_natCast_iff midCarry 13669323718305 factor).symm.trans h

theorem exclude_if_higher_differs (hd : higher≠13985080085351) :
    ¬ ∃ n : ℕ, OeisA113010.a n=n ∧ (Nat.digits 10 n).length=10^411*2 :=
  exclude_if_middle_differs (fun h => hd (original_target_iff.mp h))

end A113010Gap.Two411.MiddleFive
