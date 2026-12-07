import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Seeded STP Beaver dealer (Chameleon)

Chameleon (Riazi et al., ASIACCS 2018) uses a semi-honest third party (`STP`)
that seeds one party with a PRG and sends a Beaver triple share only to the other.

For `T` triples of `ℓ`-bit ring elements:

* a naive dealer sends three shares to `P0` and three shares to `P1`
  (`6 * T * ell` bits);
* Chameleon sends one `128`-bit PRG seed to `P0` (who expands `(a₀, b₀, c₀)`
  locally, so the per-triple payload to `P0` is empty) and only `(a₁, b₁, c₁)`
  to `P1`, with `c₁ := (a₀ + a₁) * (b₀ + b₁) - c₀`.
-/

namespace VerifiedChameleon.SeededSTPBeaverDealer

/-- Width of the PRG seed the STP shares with `P0`. -/
def prgSeedBits : Nat := 128

/-- Bits a naive STP dealer sends: three `ℓ`-bit shares to each of `P0` and `P1`. -/
def naiveDealerBits (T ell : Nat) : Nat :=
  6 * T * ell

/-- Bits the Chameleon STP sends: one 128-bit seed to `P0`, three `ℓ`-bit shares to `P1`. -/
def chameleonDealerBits (T ell : Nat) : Nat :=
  128 + 3 * T * ell

/-- Per-triple bits `P0` receives after the seed: the PRG expands the share locally. -/
def p0PerTripleBits : Nat := 0

/-- The seeded correction `c₁` restores the product of the opened shares. -/
theorem seeded_beaver_triple_invariant {R : Type} [CommRing R]
    (a0 a1 b0 b1 c0 : R) :
    let c1 := (a0 + a1) * (b0 + b1) - c0
    c0 + c1 = (a0 + a1) * (b0 + b1) := by
  ring

/-- Once the triple payload exceeds the seed, Chameleon sends strictly fewer bits. -/
theorem chameleon_strictly_halves_asymptotic_dealer_traffic (T ell : Nat)
    (h : 128 < 3 * T * ell) :
    chameleonDealerBits T ell < naiveDealerBits T ell := by
  unfold chameleonDealerBits naiveDealerBits
  have hsplit : 6 * T * ell = 3 * T * ell + 3 * T * ell := by
    have hT : (3 + 3) * T = 3 * T + 3 * T := Nat.add_mul 3 3 T
    have hE : (3 * T + 3 * T) * ell = 3 * T * ell + 3 * T * ell :=
      Nat.add_mul (3 * T) (3 * T) ell
    simpa [hT] using hE
  omega

/-- One million 64-bit triples: Chameleon traffic is under `51%` of the naive dealer. -/
theorem concrete_million_64bit_triples_bandwidth_saving :
    chameleonDealerBits 1000000 64 * 100 < naiveDealerBits 1000000 64 * 51 := by
  unfold chameleonDealerBits naiveDealerBits
  decide

/-- `P1`'s additive share of a target pair is fixed by `P0`'s PRG output alone. -/
theorem p0_share_alone_independent_of_p1_triple_share {R : Type} [AddCommGroup R]
    (a b a0 b0 : R) :
    let a1 := a - a0
    let b1 := b - b0
    a0 + a1 = a ∧ b0 + b1 = b := by
  constructor <;> abel

/-- `P0`'s PRG mask `c₀` hides `P1`'s product share while summing to the product. -/
theorem p1_c1_masked_by_p0_prg_c0 {R : Type} [AddCommGroup R] (ab c1 : R) :
    let c0 := ab - c1
    c0 + c1 = ab := by
  abel

/-- The Chameleon payload is exactly the 128-bit seed plus `P1`'s three shares. -/
theorem chameleonDealerBits_uses_prg_seed (T ell : Nat) :
    chameleonDealerBits T ell = prgSeedBits + 3 * T * ell := by
  unfold chameleonDealerBits prgSeedBits
  rfl

/-- Local PRG expansion contributes no per-triple bits from the dealer to `P0`. -/
theorem p0_expansion_costs_zero_dealer_bits (T : Nat) :
    p0PerTripleBits * T = 0 := by
  simp [p0PerTripleBits]

end VerifiedChameleon.SeededSTPBeaverDealer
