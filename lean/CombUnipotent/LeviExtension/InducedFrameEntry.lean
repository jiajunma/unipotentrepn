import CombUnipotent.LeviExtension.InducedFramePair
import CombUnipotent.LeviExtension.InducedFrameBracket
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Real adjoint entries have the bracket derivative. -/
theorem adjointFrameCurve_derivative [DecidableEq κ] (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (h0 : F 0 = 1) (h1 : J 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) ((-U) a b) 0) (N : ι → Matrix κ κ ℂ) (i j : ι) : HasDerivAt (fun t : ℝ => adjointFrameCurve N F J t i j) ((adjointFrameTangent N U) i j) 0 := by
  have h := frame_pair_derivative (F := fun t : ℝ => F t * N j * J t)
    (U := U * N j - N j * U)
    (fun a b => frame_conjugation_derivative F J U h0 h1 hF hJ (N j) a b) (N i)
  change HasDerivAt (fun t : ℝ => realFrameEntry (N i) (F t * N j * J t))
    (realFrameEntry (N i) (U * N j - N j * U)) 0
  exact h

end BMSZ.Theory.LeviExtension
