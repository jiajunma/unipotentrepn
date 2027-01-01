import CombUnipotent.LeviExtension.InducedFrameReal
import CombUnipotent.LeviExtension.InducedFrameTrace
import CombUnipotent.LeviExtension.InducedFrameLeft
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The derivative commutes with the fixed real trace pairing. -/
theorem frame_pair_derivative (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ)
    (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0)
    (M : Matrix κ κ ℂ) :
    HasDerivAt (fun t : ℝ => realFrameEntry M (F t)) (realFrameEntry M U) 0 := by
  unfold realFrameEntry
  apply frame_real_derivative
  apply frame_trace_derivative (fun t => Mᴴ * F t) (Mᴴ * U)
  intro a b
  exact frame_left_derivative F U hF Mᴴ a b

end BMSZ.Theory.LeviExtension
