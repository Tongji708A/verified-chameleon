import Mathlib.Tactic.Ring

/-!
# One-round online Beaver multiplication (Chameleon)

Chameleon (Riazi et al., ASIACCS 2018) multiplies secret-shared ring elements
in one online round. Parties hold additive shares `x = x₀ + x₁`, `y = y₀ + y₁`
and a Beaver triple with `c₀ + c₁ = (a₀ + a₁) * (b₀ + b₁)`.

They open the public masks

* `e := (x₀ - a₀) + (x₁ - a₁)`
* `d := (y₀ - b₀) + (y₁ - b₁)`

and locally form output shares

* `z₀ := c₀ + e * b₀ + d * a₀ + e * d`
* `z₁ := c₁ + e * b₁ + d * a₁`

so that `z₀ + z₁ = x * y`.
-/

namespace VerifiedChameleon.OnlineBeaverRingMultiply

/-- Output share held by `P0` after the masks `e` and `d` are public. -/
def z0 {R : Type} [CommRing R] (c0 e b0 d a0 : R) : R :=
  c0 + e * b0 + d * a0 + e * d

/-- Output share held by `P1`. The cross term `e * d` is added only on `P0`. -/
def z1 {R : Type} [CommRing R] (c1 e b1 d a1 : R) : R :=
  c1 + e * b1 + d * a1

/-- Public mask of the first input: each party opens its local difference. -/
def openedE {R : Type} [CommRing R] (x0 a0 x1 a1 : R) : R :=
  (x0 - a0) + (x1 - a1)

/-- Public mask of the second input. -/
def openedD {R : Type} [CommRing R] (y0 b0 y1 b1 : R) : R :=
  (y0 - b0) + (y1 - b1)

/-- The two local output shares reconstruct the exact product `x * y`. -/
theorem beaver_online_shares_sum_to_exact_product {R : Type} [CommRing R]
    (x0 x1 y0 y1 a0 a1 b0 b1 c0 c1 e d : R)
    (h_triple : c0 + c1 = (a0 + a1) * (b0 + b1))
    (he : e = (x0 - a0) + (x1 - a1))
    (hd : d = (y0 - b0) + (y1 - b1)) :
    (c0 + e * b0 + d * a0 + e * d) + (c1 + e * b1 + d * a1) =
      (x0 + x1) * (y0 + y1) := by
  have h1 :
      (c0 + e * b0 + d * a0 + e * d) + (c1 + e * b1 + d * a1) =
        (c0 + c1) + e * (b0 + b1) + d * (a0 + a1) + e * d := by
    ring
  rw [h1, h_triple, he, hd]
  ring

/-- The opened mask equals the difference of the reconstructed secrets. -/
theorem opened_mask_e_equals_x_minus_a {R : Type} [CommRing R] (x0 x1 a0 a1 : R) :
    ((x0 - a0) + (x1 - a1) : R) = (x0 + x1) - (a0 + a1) := by
  ring

/-- Any candidate secret `x'` is consistent with the observed mask via `a' := x' - e`. -/
theorem opened_mask_e_perfectly_hides_x {R : Type} [CommRing R] (e x' : R) :
    let a' := x' - e
    x' - a' = e := by
  show x' - (x' - e) = e
  ring

/-- Two independent Beaver products sum to the bilinear dot product. -/
theorem bilinear_dot_product_2_dim {R : Type} [CommRing R]
    (a b c0 c1 a' b' c0' c1' x y e d x' y' e' d' : R)
    (h : c0 + c1 = a * b) (h' : c0' + c1' = a' * b')
    (he : e = x - a) (hd : d = y - b)
    (he' : e' = x' - a') (hd' : d' = y' - b') :
    ((c0 + e * b + d * a + e * d) + c1) +
        ((c0' + e' * b' + d' * a' + e' * d') + c1') =
      x * y + x' * y' := by
  have h1 :
      ((c0 + e * b + d * a + e * d) + c1) +
          ((c0' + e' * b' + d' * a' + e' * d') + c1') =
        (c0 + c1) + e * b + d * a + e * d +
          ((c0' + c1') + e' * b' + d' * a' + e' * d') := by
    ring
  rw [h1, h, h', he, hd, he', hd']
  ring

/-- A public weight scales each share locally; the parties exchange nothing. -/
theorem public_constant_scale_free_local_op {R : Type} [CommRing R] (w x0 x1 : R) :
    w * x0 + w * x1 = w * (x0 + x1) := by
  ring

/-- The named share functions match the protocol formulas. -/
theorem z0_z1_sum_eq_product {R : Type} [CommRing R]
    (x0 x1 y0 y1 a0 a1 b0 b1 c0 c1 : R)
    (h_triple : c0 + c1 = (a0 + a1) * (b0 + b1)) :
    z0 c0 (openedE x0 a0 x1 a1) b0 (openedD y0 b0 y1 b1) a0 +
        z1 c1 (openedE x0 a0 x1 a1) b1 (openedD y0 b0 y1 b1) a1 =
      (x0 + x1) * (y0 + y1) := by
  unfold z0 z1 openedE openedD
  exact beaver_online_shares_sum_to_exact_product x0 x1 y0 y1 a0 a1 b0 b1 c0 c1
    (openedE x0 a0 x1 a1) (openedD y0 b0 y1 b1) h_triple rfl rfl

end VerifiedChameleon.OnlineBeaverRingMultiply
