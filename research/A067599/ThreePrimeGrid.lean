import ThreePrimeChecks

/-! # Kernel-checked intervals for repeated exponents in A067599 -/

namespace A067599Three.Check

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small_grid : grid 0 4 16 = true := by
  kernelTable 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem large_grid : grid 64 8 117 = true := by
  kernelTable 3

theorem nonlinear_checked {p k i : ℕ} (hp : p < 1000) (hk : k < 9) (hi : i < 22) :
    nonlinearAt p k i = true := by
  by_cases hs : p < 64
  · have H := use_below (use_below (use_below (use_below small_grid hk)
      (show p/4 < 16 by omega)) hi) (show p%4 < 4 by omega)
    have hp' : 0+4*(p/4)+p%4 = p := by omega
    simpa only [hp'] using H
  · have H := use_below (use_below (use_below (use_below large_grid hk)
      (show (p-64)/8 < 117 by omega)) hi) (show (p-64)%8 < 8 by omega)
    have hp' : 64+8*((p-64)/8)+(p-64)%8 = p := by omega
    simpa only [hp'] using H

end A067599Three.Check
