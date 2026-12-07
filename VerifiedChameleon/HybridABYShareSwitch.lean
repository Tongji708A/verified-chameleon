import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Positivity

/-!
# Arithmetic–Yao–arithmetic ReLU share switch (Chameleon)

Chameleon (Riazi et al., ASIACCS 2018) evaluates a ReLU by switching an
additive arithmetic sharing into a garbled circuit and back.

Parties hold `x = x0 + x1`. The circuit reconstructs that sum on Yao wires,
computes `relu (x0 + x1)`, and masks the result with `P0`'s fresh mask `r0`.
`P1` receives `y1 := relu (x0 + x1) - r0` and `P0` holds `y0 := r0`, so the
arithmetic shares again reconstruct the exact activation.
-/

namespace VerifiedChameleon.HybridABYShareSwitch

/-- Pointwise ReLU on the integers: positive inputs pass through, the rest map to zero. -/
def relu (x : ℤ) : ℤ :=
  if 0 < x then x else 0

/-- `P0`'s output share is the fresh output mask. -/
def y0 (r0 : ℤ) : ℤ :=
  r0

/-- `P1`'s output share is the masked activation produced by the garbled circuit. -/
def y1 (x0 x1 r0 : ℤ) : ℤ :=
  relu (x0 + x1) - r0

/-- Adding the mask back to `P1`'s share recovers the circuit's ReLU output. -/
theorem a2y2a_relu_reconstructs_exact_activation (x0 x1 r0 : ℤ) :
    r0 + (relu (x0 + x1) - r0) = relu (x0 + x1) := by
  omega

/-- Every ReLU output is nonnegative. -/
theorem relu_nonnegative (x : ℤ) : 0 ≤ relu x := by
  unfold relu
  split_ifs <;> omega

/-- ReLU is a projection: applying it twice does nothing. -/
theorem relu_idempotent (x : ℤ) : relu (relu x) = relu x := by
  unfold relu
  split_ifs <;> omega

/-- An observed `y1` is compatible with every candidate activation `v` via `r0' := v - y1`. -/
theorem p1_output_share_hides_activation (y1 v : ℤ) :
    let r0' := v - y1
    r0' + y1 = v := by
  omega

set_option linter.unnecessarySeqFocus false in
/-- A positive fixed-point scale passes through ReLU on a positive activation. -/
theorem fixed_point_scale_positive_preserved_by_relu {s x : ℤ} (hs : 0 < s) (hx : 0 < x) :
    relu (s * x) = s * relu x := by
  unfold relu
  have : 0 < s * x := mul_pos hs hx
  split_ifs <;> omega

end VerifiedChameleon.HybridABYShareSwitch
