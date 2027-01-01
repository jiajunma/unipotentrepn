import CombUnipotent.Annihilator.SeriesRayBlock
import CombUnipotent.Annihilator.SeriesSpectrumSlots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-! # Placements of linear block strings on the tested axes

Each block has one more position than its index. The two signs in this
calculation have different roles. The reciprocal choice reverses the
logarithm and the real sign enters the determinant factor.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical

variable {ι β : Type}

/-- All positions in a labelled collection of blocks. -/
abbrev raySlots (k : β → ℕ) := Σ z : β, Fin (k z + 1)

/-- The doubled signed exponent before choosing reciprocals. -/
def rayEntry (k : β → ℕ) (p : raySlots k) : ℝ :=
  (k p.1 : ℝ) - 2 * (p.2.val : ℝ)

/-- Double the absolute exponents, retaining the integer positions. -/
def rayHeight (k : β → ℕ) (p : raySlots k) : ℕ :=
  stringEntry (k p.1) p.2.val

/-- Choose reciprocals exactly at the negative string entries. -/
def rayFlip (k : β → ℕ) (e : ι ≃ raySlots k) (i : ι) : Bool :=
  decide (rayEntry k (e i) < 0)

/-- The exponent assigned to each original axis. -/
def rayExponent (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (i : ι) : ℝ :=
  raySign (δ i) * rayEntry k (e i)

/-- The axis in a specified block and position. -/
def rayIndex (k : β → ℕ) (e : ι ≃ raySlots k) (z : β) (j : Fin (k z + 1)) : ι :=
  e.symm ⟨z, j⟩

/-- Ordered logarithms attached to the positions of one block. -/
def rayArguments (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool)
    (u : ι → ℝ) (z : β) (j : Fin (k z + 1)) : ℝ :=
  raySign (δ (rayIndex k e z j)) * u (rayIndex k e z j)

/-- The real signs of the eigenvalues in each block. -/
def raySigns (k : β → ℕ) (e : ι ≃ raySlots k) (s : ι → Bool)
    (z : β) (j : Fin (k z + 1)) : Bool :=
  s (rayIndex k e z j)

/-- All pairs within a block separate in the indicated order along the chosen path. -/
def rayOrder (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (a b : ι → ℝ) : Prop :=
  ∀ (z : β) (i j : Fin (k z + 1)), i < j →
    Tendsto (fun t ↦ rayArguments k e δ (axisPath a b t) z i -
      rayArguments k e δ (axisPath a b t) z j) atTop atTop

variable [Fintype β]

/-- The product in (S6) for one assignment, without its inducing sign. -/
def rayFactors (k : β → ℕ) (e : ι ≃ raySlots k) (δ s : ι → Bool) (u : ι → ℝ) : ℝ :=
  ∏ z, rayBlock (raySigns k e s z) (rayArguments k e δ u z)

/-- All correction factors for one assignment. -/
def rayRemainder (k : β → ℕ) (e : ι ≃ raySlots k) (δ s : ι → Bool) (u : ι → ℝ) : ℝ :=
  ∏ z, rayRest (raySigns k e s z) (rayArguments k e δ u z)

end BMSZ.Counting.Continuation.AV.Packet
