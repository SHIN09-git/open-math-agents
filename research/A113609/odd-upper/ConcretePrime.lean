import OddExclusion

/-! # An explicit prime in the old all-minus-one class, with a cutoff of 100 -/

namespace A113609.OddUpper
open MinusOne

/-- A special case of Pocklington's criterion. Modulo every prime factor of n,
u has order s³, forcing that factor to exceed the square root of n. -/
private theorem prime_of_cube_order {n s u t : ℕ} (hs : s.Prime) (hn : 1<n) (ht : 1≤t)
    (size : n < (s^3)^2) (co : (t-1).Coprime n)
    (hu : u^(s^2) ≡ t [MOD n]) (hts : t^s ≡ 1 [MOD n]) : n.Prime := by
  by_contra bad
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have dq : q∣n := Nat.minFac_dvd n
  have z : (u : ZMod q)^(s^2)=(t : ZMod q) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.of_dvd dq)
  have v : (t : ZMod q)^s=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hts.of_dvd dq)
  have nz : (t : ZMod q)≠1 := by
    intro e
    have rt := (ZMod.natCast_eq_natCast_iff t 1 q).mp (by simpa using e)
    have dt := (Nat.modEq_iff_dvd' ht).mp rt.symm
    exact hq.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd dt dq)
  have full : (u : ZMod q)^(s^3)=1 := by rw [show s^3=s^2*s by ring,pow_mul,z,v]
  have ord : orderOf (u : ZMod q)=s^3 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (pow_pos hs.pos 3) full
    intro l hl hd
    have eq := (Nat.prime_dvd_prime_iff_eq hl hs).mp (hl.dvd_of_dvd_pow hd)
    subst l
    rw [show s^3/s=s^2 by rw [show s^3=s^2*s by ring, Nat.mul_div_cancel _ hs.pos],z]
    exact nz
  have unz : (u : ZMod q)≠0 := by
    intro e
    rw [e,zero_pow (pow_pos hs.pos 3).ne'] at full
    exact zero_ne_one full
  have div := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one unz)
  rw [ord] at div
  have h := hq.one_lt
  have le := Nat.le_of_dvd (by omega : 0<q-1) div
  have sq := Nat.pow_le_pow_left (show s^3≤q by omega) 2
  exact (Nat.not_lt_of_ge (sq.trans (Nat.minFac_sq_le_self (by omega) bad))) size

def examplePrime : ℕ := 110373262772572401171654706615836152834101341751962450172096038722769110543065007156209979613067587910331971560752204048567841724516171437350840428873951907005187589023387484155510728817575446865696092412992096343771277830439
private def witness : ℕ := 99164217500451422624640515061596455007919059769719095076371086388349453951656440848883293446945108312941752672384629814913461154361946491349709243354332621907053405181393833161366874391482650976376484316482016926413355352902
private def witnessPower : ℕ := 107781929226982957872412751126166144802813857964788229718776529458459584646356321034080383934056417890293775076166470780245946611596609953840039404935432951417139705347036066344960552366820815556255075807982805513790906135230

set_option maxRecDepth 8192 in
theorem example_prime : examplePrime.Prime := by
  apply prime_of_cube_order (s:=marker) (u:=witness) (t:=witnessPower) marker_prime (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,←binPow_eq]
    decide +kernel
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,←binPow_eq]
    decide +kernel

theorem example_old_residue : examplePrime ≡ fiveMod-1 [MOD fiveMod] := by decide +kernel

/-- A candidate at this explicit prime has 3|a or 5|a, and every prime
divisor of b exceeds 100. The polynomial estimates are unnecessary here. -/
theorem example_exponents {r a b : ℕ} (hr : r.Prime) (ha : 2≤a) (hb : 2≤b)
    (gap : examplePrime^a+2=r^b) : Odd b ∧ (3∣a ∨ 5∣a) ∧ ∀ l : ℕ, l.Prime → l∣b → 100<l := by
  apply candidate_constraints example_prime hr ha hb (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ gap
  have chk : ∀ l : Fin 101, l.val.Prime → ¬l.val∣coreMod →
      examplePrime ≡ l.val-1 [MOD l.val^2] := by decide +kernel
  intro l hl hs hd
  exact chk ⟨l,by omega⟩ hl hd

end A113609.OddUpper
