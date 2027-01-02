import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedForwardStar
import CombUnipotent.LeviExtension.InducedFrameInverse

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- A unitary matrix path through one has a skew Hermitian derivative. -/
theorem levi_forward_skew (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ i j : κ, HasDerivAt (fun t : ℝ => F t i j) (U i j) 0) (hf : F 0 = 1) (hu : ∀ t, F t * (F t)ᴴ = 1) : Uᴴ = -U := by
  exact frame_derivative_inverse F (fun t => (F t)ᴴ) U Uᴴ hf
    (by simp only [hf, Matrix.conjTranspose_one]) hF
    (levi_forward_star F U hF) hu

end BMSZ.Theory.LeviExtension
