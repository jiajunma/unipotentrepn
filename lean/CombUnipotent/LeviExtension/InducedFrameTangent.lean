import CombUnipotent.LeviExtension.InducedFrameFunctional
import CombUnipotent.LeviExtension.InducedFrameZero
import CombUnipotent.LeviExtension.InducedFrameHermitian
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Read the trace from the original tangent before splitting off the compact part. -/
theorem adjointFrameTangent_original [Fintype ι] (N : ι → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hb : (B - U)ᴴ = -(B - U)) : Matrix.trace (adjointFrameTangent N U) = (Matrix.trace (B * adjointTraceMatrix N)).re := by
  rw [adjointFrameTangent_trace N U]
  have h := frame_skew_real_trace (B - U) (adjointTraceMatrix N) hb
    (adjointTraceMatrix_hermitian N)
  rw [sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact (sub_eq_zero.mp h).symm

end BMSZ.Theory.LeviExtension
