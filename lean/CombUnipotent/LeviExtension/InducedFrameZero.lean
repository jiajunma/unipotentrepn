import CombUnipotent.LeviExtension.InducedFramePure
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The skew factor gives zero real part. -/
theorem frame_skew_real_trace (X : Matrix κ κ ℂ) (D : Matrix κ κ ℂ) (hx : Xᴴ = -X) (hd : Dᴴ = D) : (Matrix.trace (X * D)).re = 0 := by
  have h := congrArg Complex.re (frame_skew_trace X D hx hd)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
  linarith

end BMSZ.Theory.LeviExtension
