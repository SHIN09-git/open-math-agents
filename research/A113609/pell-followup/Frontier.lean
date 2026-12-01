import UnitCertificate

/-! Certified positive fundamental solution for a semiprime in the new search
interval. X and Y are hexadecimal integer literals; the 50 triples rule out all
possible prime power indices below 233. -/

namespace A113609.Followup

open Pell

private def X : ℕ := 0x10c1dcf1c99c346bad1ee7e84864909d325eef525df72cb8531cd6c4cdaff718482b4c48e11005a4badf50db04a4998d01ce0fcac4c746a4b32d25666edb9fda6585d3d5c76adf909c986a174119cb3915174bfcd48f500ec5ae93280bf5d4d953db9ecb55a02be32943eb1fb1400084537bc777a3dd6ac498247448ed74deaab013de2c4dda0c82ed5b8798bf6224230da527f73fadbfaf33f348782e21918e3869a8c10e0f74e5fa913fc8dfec7023542c0884936ee8530b417a01b51b637cad71a14fd0c1910ae23d19c23bb91a0f3bae8d77549963e7e7d042ae25143e651999918bc98f41e986942d13f5fa331ab8108da61823ca81979a5252038c3c3c85b86834a9ff690d762cf1ab1a43b89c9af9e9470e3b67cc9a4786e20e458c162df9c9b46c41ed410a1a055639772c8abb11f533da261deadd9040ad9a73452a64167a3ee3b85ceb96901c10d1151ce0725ca04fb33a87cd3176caaec9165a91cfc689610f2547bc936b0f96ba45903d6c15a708009ef09fe9b2f0c2b9381a052fa0f2ef122ccf8a8da380771ccb24c1e8531d3c3380277d513ed78f944a0d2692061da19d2c7631f39893bf3c8e0a7eae6f7c456eeac590ac994d8a8acb087b2ab255b1bbee2b13adfe137cfe80d1b18698678e4c1a7e8bc7138eb7a7bbfb57e9709508ed7cc628e2e2fba78f3b5aec1e5de5f1fc718a82ba4d295f2eef50c81bd0cf08d7728c2306b049b089a83e50f86e13aba3a6ddfdfa4e228de53e8af27f729a604e76d805778d6022442ecf0dc51424683c86f6d30a310d8d54b13f56652dc99632f09ad6b3674a810789a799d33bc9011da7159cabcbe45f6563d0fe297341423dd5f9a15cc5268811a7f5fcc7ad79c7879cdd07d99ebecc388e46f44413ef124ae450a00758001314f4e8ef13b64a6d5a21d3574cc65f3351068d48c899cb59dea
private def Y : ℕ := 0x1289b0c150ca46a1c21be7e3f5ddc5cea9103fa63f5588408f93593c61ec0e56daefab70b667beaf5fdb2daee5596e0c16f44488456f2f3ff42b54b46a28e5ea0e8bf82b46c94e4ed6e955aa767de5657a8adcdd14abc8708d093c392fc4695780472927705f06bb2f63a17e706e04198cc1fb4ea9cd867ccdabbd2f8c04922f5ac6f4a432693aadb8d627285808bf109286efb081357951ac68223b7654f7cf8d33ed909a9247db444404cc88f18d347426c8caee01afb5947d9d7ed99b6a8985fd42adbd7f3b96132095bce9949eb60e1c65bf0ddd92b6f1e5cf2e04955390bd41c0875689a22d6a3cdaa37c45338e52232c9d1022a227195487a7fe53ff582b70c1b81e078569ed26c168564722949e8095a62f763acfdd4f0cf25bfb82cf13b9651797c3cade52b3fc7382e974d34720ba2aa304406a97711ba4c44220e4796d83a4082399e6359b7edff1471af3ed97c3d441e5c14a9e5fe689685c567471550e5ab49626d984110d6cb351cf4956ba398ad56de57c53f254e57b614bd03db629e4735f1063a7480164c3973857ead3a9f4c8045bbaf2820360febc718acfdb0d6707dfe8d5c6bfb25a4d4b7d1f0033e97e58bcb822c565e3673368b8eb3b5619b7987db18ea0f3e55759705f6a5b17a82d1c79f93d0194a3f9012366d7de7e6ef93bc5f9ab832627605607556f4206af77d9424ea776c6356a035e9bae9f5178188841025194306e0976d8f88457f6b71e63fe2a4d380acb83a60a41ff4079c85d75dbdcbe1ecb8b8b2fb171ac3d45e2aedfab4867cbb869ec6023e3fc3afb30211c3f5b328f470746c6dfadf17815c04ab5d9918ae18b06e4005e5adacc3b2e75bcf5f09b5b0597c803adc4686e154d81adab67b9b59f6fe689edba605a7d548c4e9b1307b9ab1c794e9630c9784e25d94079e919262f8a3905dc2447403c5

private def tests : List PowerTest := [
  ⟨2, 11, 0⟩, ⟨3, 37, 2⟩, ⟨5, 61, 10⟩, ⟨7, 43, 17⟩,
  ⟨11, 23, 9⟩, ⟨13, 79, 18⟩, ⟨17, 137, 48⟩, ⟨19, 419, 72⟩,
  ⟨23, 139, 31⟩, ⟨29, 233, 7⟩, ⟨31, 1303, 36⟩, ⟨37, 593, 72⟩,
  ⟨41, 83, 41⟩, ⟨43, 947, 435⟩, ⟨47, 283, 40⟩, ⟨53, 107, 36⟩,
  ⟨59, 709, 154⟩, ⟨61, 367, 27⟩, ⟨67, 269, 98⟩, ⟨71, 853, 100⟩,
  ⟨73, 293, 21⟩, ⟨79, 1423, 552⟩, ⟨83, 167, 41⟩, ⟨89, 1069, 42⟩,
  ⟨97, 389, 31⟩, ⟨101, 1213, 411⟩, ⟨103, 1237, 234⟩, ⟨107, 1499, 639⟩,
  ⟨109, 1091, 234⟩, ⟨113, 2939, 1042⟩, ⟨127, 3557, 519⟩, ⟨131, 263, 76⟩,
  ⟨137, 823, 346⟩, ⟨139, 7229, 2300⟩, ⟨149, 1789, 196⟩, ⟨151, 907, 331⟩,
  ⟨157, 1571, 377⟩, ⟨163, 7499, 129⟩, ⟨167, 2339, 722⟩, ⟨173, 347, 39⟩,
  ⟨179, 3581, 1617⟩, ⟨181, 1811, 683⟩, ⟨191, 383, 27⟩, ⟨193, 773, 317⟩,
  ⟨197, 4729, 1893⟩, ⟨199, 2389, 821⟩, ⟨211, 14771, 3862⟩, ⟨223, 7583, 1491⟩,
  ⟨227, 5449, 1047⟩, ⟨229, 5039, 2025⟩]

private def point : Solution₁ 230000000565467 :=
  Solution₁.mk (X : ℤ) (Y : ℤ) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fundamental : IsFundamental point := by
  apply fundamental_by_power_tests point (by decide) (by decide)
    (b := 10000000) (B := 233) (by decide) (by decide) (by decide) tests
  · apply List.all_eq_true.mpr
    intro c hc
    apply decide_eq_true
    simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · norm_num
      · decide
      · decide
      · decide +kernel
  · decide

private theorem frontier_prime : Nat.Prime 20909090960497 := by
  have fast (k : ℕ) : (7 : ZMod 20909090960497)^k = npowBinRec k 7 := by
    change npowRecAuto k (7 : ZMod 20909090960497) = _
    rw [npowRec_eq_npowBinRec]
  apply lucas_primality _ (7 : ZMod 20909090960497)
  · rw [fast]; decide
  · intro q hq hd
    change q ∣ 2^4*3^2*17*97*167*527273 at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 167),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 527273)] at hd
    rcases hd with ((((h | h) | rfl) | rfl) | rfl) | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
      subst q; rw [fast]; decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
      subst q; rw [fast]; decide
    all_goals rw [fast]; decide

private theorem two_primes {a b n : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a≠b)
    (da : a∣n) (db : b∣n) : ¬ IsPrimePow n := by
  intro hn
  obtain ⟨t, _, unique⟩ := isPrimePow_iff_unique_prime_dvd.mp hn
  exact hab ((unique a ⟨ha,da⟩).trans (unique b ⟨hb,db⟩).symm)

theorem frontier_bases : Nat.Prime 11 ∧ Nat.Prime 20909090960497 ∧
    (230000000565467 : ℕ) = 11*20909090960497 := ⟨by norm_num,frontier_prime,by decide⟩

/-- This fundamental denominator is odd and divisible by 11 only among the two
base primes. Both neighbors have two distinct certified prime divisors. -/
theorem frontier_result :
    ∃ f : Solution₁ 230000000565467, IsFundamental f ∧ Odd f.y ∧
      Int.gcd f.y 230000000565467=11 ∧ ¬ (230000000565467 : ℤ) ∣ f.y ∧
      ¬IsPrimePow (f.x-1).toNat ∧ ¬IsPrimePow (f.x+1).toNat := by
  refine ⟨point, fundamental, by decide, by decide, by decide, ?_, ?_⟩
  · exact two_primes (by norm_num : Nat.Prime 23333) frontier_prime (by decide) (by decide) (by decide)
  · exact two_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)
      (by decide) (by decide) (by decide)

end A113609.Followup
