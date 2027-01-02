import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedFrameProduct
import CombUnipotent.LeviExtension.InducedFrameConstant

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- A two-sided constant product transports an entrywise derivative. -/
theorem levi_orbit_product (L R : Matrix κ κ ℂ) (F : ℝ → Matrix κ κ ℂ) (A : Matrix κ κ ℂ) (hF : ∀ i j : κ, HasDerivAt (fun t : ℝ => F t i j) (A i j) 0) :
    ∀ i j : κ, HasDerivAt (fun t : ℝ => (L * F t * R) i j) ((L * A * R) i j) 0 := by
  have h : ∀ i j : κ, HasDerivAt (fun t : ℝ => (L * F t) i j) ((L * A) i j) 0 := by
    intro i j
    simpa only [Matrix.zero_mul, zero_add] using
      frame_product_derivative (fun _ => L) F 0 A (frame_constant_derivative L) hF i j
  intro i j
  simpa only [Matrix.mul_zero, add_zero] using
    frame_product_derivative (fun t => L * F t) (fun _ => R) (L * A) 0 h
      (frame_constant_derivative R) i j

end BMSZ.Theory.LeviExtension
