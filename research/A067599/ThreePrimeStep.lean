import OMAReductions.R_OeisA67599_conjecture_R2
import ThreePrimeTail

/-! The unconditional three-prime theorem proves the exact H2 in the submitted reduction. -/

theorem A067599Three.reduction_H2 : OMA.R_OeisA67599_conjecture_R2.H2 := by
  intro p q r a b c hp hq hr hpq hqr ha hb hc
  exact A067599Three.three_prime_iff hp hq hr hpq hqr ha hb hc

#print axioms A067599Three.reduction_H2
