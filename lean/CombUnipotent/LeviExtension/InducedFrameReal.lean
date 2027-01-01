import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The real part commutes with real parameter differentiation. -/
theorem frame_real_derivative (f : ℝ → ℂ) (b : ℂ) (h : HasDerivAt f b 0) :
    HasDerivAt (fun t : ℝ => (f t).re) (b.re) 0 := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

end BMSZ.Theory.LeviExtension
