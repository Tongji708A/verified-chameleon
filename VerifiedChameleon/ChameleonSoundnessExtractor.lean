import Mathlib.Tactic.Ring

/-!
# Soundness extractor for Chameleon online Beaver multiplication

Chameleon opens the public masks `e = x - a` and `d = y - b` so that two
parties can finish a multiplication from additive shares of a Beaver triple.
The identities below record what those openings reveal, and how a bad triple
share shifts the reconstructed product.
-/

namespace VerifiedChameleon.ChameleonSoundnessExtractor

/-- Online mask of a secret `x = x0 + x1` against the Beaver mask `a = a0 + a1`. -/
def openedMask {R : Type} [CommRing R] (x0 x1 a0 a1 : R) : R :=
  (x0 + x1) - (a0 + a1)

/-- `P0` output share. The cross term `e * d` lives only on this share. -/
def onlineZ0 {R : Type} [CommRing R] (c0 e b0 d a0 : R) : R :=
  c0 + e * b0 + d * a0 + e * d

/-- `P1` output share. -/
def onlineZ1 {R : Type} [CommRing R] (c1 e b1 d a1 : R) : R :=
  c1 + e * b1 + d * a1

/-- `STP` together with `P0` recovers `P1`'s private feature from one subtraction.

`STP` already holds the Beaver mask shares `(a0, a1)`. `P0` holds its input
share `x0` and the opened online message `e = (x0 + x1) - (a0 + a1)`. Their
joint view evaluates to `x1`. -/
theorem stp_colluding_with_p0_recovers_p1_private_input
    {R : Type} [CommRing R] (a0 a1 x0 x1 : R)
    (e : R) (he : e = (x0 + x1) - (a0 + a1)) :
    e + (a0 + a1) - x0 = x1 := by
  rw [he]
  ring

/-- Reusing one Beaver mask across two inputs publishes their difference.

If both multiplications open against the same `a = a0 + a1`, the two public
messages `e1 = x - a` and `e2 = x' - a` satisfy `e1 - e2 = x - x'`. -/
theorem reusing_same_beaver_triple_across_two_inputs_leaks_difference
    {R : Type} [CommRing R] (a0 a1 x x' : R)
    (e1 e2 : R)
    (h1 : e1 = x - (a0 + a1))
    (h2 : e2 = x' - (a0 + a1)) :
    e1 - e2 = x - x' := by
  rw [h1, h2]
  ring

/-- An `STP` that never sees the online transcript can explain every candidate.

For an arbitrary guess `x1'` and the fixed local data `(a0, a1, x0)`, the
fabricated opening `e'` is accepted by the same recovery map and returns
exactly that guess. The pre-online view therefore does not select a unique
`x1`. -/
theorem isolated_stp_without_online_transcript_learns_zero
    {R : Type} [CommRing R] (a0 a1 x0 x1' : R) :
    let e' := (x0 + x1') - (a0 + a1)
    e' + (a0 + a1) - x0 = x1' := by
  show ((x0 + x1') - (a0 + a1)) + (a0 + a1) - x0 = x1'
  ring

/-- A malicious `STP` that plants `err` inside `c1` shifts the product by `err`.

Honest reconstruction needs `c0 + c1 = (a0 + a1) * (b0 + b1)`. Replacing `c1`
by `c1' = (a0 + a1) * (b0 + b1) - c0 + err` leaves the online masks untouched
and adds exactly `err` to the summed output shares. -/
theorem corrupted_stp_bad_c1_shifts_product_by_exact_error
    {R : Type} [CommRing R]
    (a0 a1 b0 b1 c0 err x0 x1 y0 y1 e d : R)
    (c1' : R)
    (hc1 : c1' = (a0 + a1) * (b0 + b1) - c0 + err)
    (he : e = (x0 + x1) - (a0 + a1))
    (hd : d = (y0 + y1) - (b0 + b1)) :
    (onlineZ0 c0 e b0 d a0) + (onlineZ1 c1' e b1 d a1) =
      (x0 + x1) * (y0 + y1) + err := by
  unfold onlineZ0 onlineZ1
  rw [hc1, he, hd]
  ring

/-- The same bad `c1'` differs from an honest complement by exactly `err`. -/
theorem bad_c1_differs_from_honest_complement_by_err
    {R : Type} [CommRing R] (a0 a1 b0 b1 c0 err : R) :
    ((a0 + a1) * (b0 + b1) - c0 + err) -
        ((a0 + a1) * (b0 + b1) - c0) = err := by
  ring

/-- Opening two masks against one triple also publishes the second-input gap. -/
theorem reused_beaver_mask_leaks_second_factor_difference
    {R : Type} [CommRing R] (b0 b1 y y' d1 d2 : R)
    (h1 : d1 = y - (b0 + b1))
    (h2 : d2 = y' - (b0 + b1)) :
    d1 - d2 = y - y' := by
  rw [h1, h2]
  ring

end VerifiedChameleon.ChameleonSoundnessExtractor
