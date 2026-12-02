import OddCover

/-! # An upper-base obstruction for odd b, including pairs surviving the old moduli -/

namespace A113609.OddUpper
open MinusOne

/-- Reflect the same divisors through the equation p^a = r^b−2. -/
theorem upper_three_or_five {p r a b : ℕ} (hp : p.Prime) (large : 1321<p) (ob : Odd b)
    (hr : r ≡ coverMod-coverSeed [MOD coverMod]) (gap : p^a+2=r^b) : 3∣b ∨ 5∣b := by
  by_contra! h
  obtain ⟨q,hq,size,dQ,_,plus⟩ := cover_factor ob h.1 h.2
  have sum : coverMod∣r+coverSeed := Nat.modEq_zero_iff_dvd.mp
    ((hr.add_right coverSeed).trans (by decide : coverMod-coverSeed+coverSeed ≡ 0 [MOD coverMod]))
  have powers := dQ.trans (sum.trans (ob.nat_add_dvd_pow_add_pow r coverSeed))
  rw [←gap] at powers
  have diff : q∣p^a := (Nat.dvd_add_left plus).mp
    (by simpa only [Nat.add_assoc,Nat.add_comm 2 (coverSeed^b)] using powers)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow diff)
  omega

theorem excluded_upper_pairs {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime) (large : 1321<p)
    (ha : 2≤a) (hb : 2≤b) (ob : Odd b) (upper : r ≡ coverMod-coverSeed [MOD coverMod])
    (p3 : 3∣p+1) (p9 : ¬3^2∣p+1) (p5 : 5∣p+1) (p25 : ¬5^2∣p+1) : p^a+2≠r^b := by
  intro gap
  have oa := ClassPell.large_gap_odd_lower hp hr (by omega) ha hb gap
  rcases upper_three_or_five hp large ob upper gap with h | h
  · exact p9 (prime_square_of_upper hp.pos hr.one_lt oa (by omega) (by decide) (by decide) h p3 gap)
  · exact p25 (prime_square_of_upper hp.pos hr.one_lt oa (by omega) (by decide) (by decide) h p5 gap)

def bothMod : ℕ := fiveMod*coverMod

/-- Every lower prime here is −1 at all the old and new small moduli. -/
theorem hard_pairs {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (lower : p ≡ bothMod-1 [MOD 15*bothMod]) (upper : r ≡ coverMod-coverSeed [MOD coverMod])
    (ha : 2≤a) (hb : 2≤b) (ob : Odd b) : p^a+2≠r^b := by
  have minp : bothMod-1≤p := by
    have bound : p%(15*bothMod)=bothMod-1 :=
      Eq.trans lower (by decide : (bothMod-1)%(15*bothMod)=bothMod-1)
    exact bound ▸ Nat.mod_le p _
  have shift : p+1 ≡ bothMod [MOD 15*bothMod] := (lower.add_right 1).trans
    (by decide : bothMod-1+1 ≡ bothMod [MOD 15*bothMod])
  apply excluded_upper_pairs hp hr (lt_of_lt_of_le (by decide : 1321<bothMod-1) minp) ha hb ob upper
  · exact (shift.dvd_iff (by decide : 3∣15*bothMod)).mpr (by decide)
  · exact fun h => (by decide : ¬3^2∣bothMod) ((shift.dvd_iff (by decide : 3^2∣15*bothMod)).mp h)
  · exact (shift.dvd_iff (by decide : 5∣15*bothMod)).mpr (by decide)
  · exact fun h => (by decide : ¬5^2∣bothMod) ((shift.dvd_iff (by decide : 5^2∣15*bothMod)).mp h)

private def upperSeed : ℕ := 5750607039211444134308913352449552548058001

/-- Both primes can be arbitrarily large even when the upper prime is 1
at all previous auxiliary moduli. This exact pair exclusion is elementary. -/
theorem unbounded_hard_pairs (B : ℕ) :
    ∃ p>B, p.Prime ∧ p ≡ bothMod-1 [MOD 15*bothMod] ∧ ∃ r>p, r.Prime ∧
      r ≡ 1 [MOD fiveMod] ∧ r ≡ coverMod-coverSeed [MOD coverMod] ∧
      ∀ a b : ℕ, 2≤a → 2≤b → Odd b → p^a+2≠r^b := by
  obtain ⟨p,pB,hp,lp⟩ := Nat.forall_exists_prime_gt_and_modEq B (by decide : 15*bothMod≠0)
    (by decide : (bothMod-1).Coprime (15*bothMod))
  obtain ⟨r,rp,hr,ur⟩ := Nat.forall_exists_prime_gt_and_modEq p (by decide : bothMod≠0)
    (by decide : upperSeed.Coprime bothMod)
  have old := (ur.of_dvd (by decide : fiveMod∣bothMod)).trans (by decide : upperSeed ≡ 1 [MOD fiveMod])
  have newc := (ur.of_dvd (by decide : coverMod∣bothMod)).trans
    (by decide : upperSeed ≡ coverMod-coverSeed [MOD coverMod])
  exact ⟨p,pB,hp,lp,r,rp,hr,old,newc,fun _ _ ha hb ob => hard_pairs hp hr lp newc ha hb ob⟩

end A113609.OddUpper
