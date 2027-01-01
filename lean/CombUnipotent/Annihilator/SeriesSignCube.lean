import CombUnipotent.Annihilator.Blocks
import Mathlib.Data.Fintype.Pi

/-! # Sign tests for mixed induction

Use one Boolean coordinate for each split axis of (S6). The sign of
an assignment is the product over the axes with a negative inducing
character, independently of the order of the axes in a block.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι : Type}

/-- A Boolean coordinate read as a real sign in the complex coefficient field. -/
def cubeSign (s : ι → Bool) (i : ι) : ℂ :=
  if s i then -1 else 1

/-- The sign monomial of an assignment. -/
def cubeWord (A : Finset ι) (s : ι → Bool) : ℂ :=
  ∏ i ∈ A, cubeSign s i

/-- Reverse one sign without changing any other axis. -/
def cubeChange (i : ι) (s : ι → Bool) (j : ι) : Bool :=
  if j = i then !(s j) else s j

variable [Fintype ι] [DecidableEq ι]

/-- Normalized coefficient extraction on the sign cube. -/
def cubeRead (A : Finset ι) (f : (ι → Bool) → ℂ) : ℂ :=
  (Fintype.card (ι → Bool) : ℂ)⁻¹ * ∑ s : ι → Bool, cubeWord A s * f s

/-- Apply the same sign projection to a family of linear tests. -/
def cubeTest {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Finset ι) (T : (ι → Bool) → V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  (Fintype.card (ι → Bool) : ℂ)⁻¹ • ∑ s : ι → Bool, cubeWord A s • T s

end BMSZ.Counting.Continuation.AV.Packet
