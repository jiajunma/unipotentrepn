import CombUnipotent.LeviExtension.InducedFrameCycle
import CombUnipotent.LeviExtension.InducedFrameSum
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The trace of the bracket matrix is a single trace functional. -/
theorem adjointFrameTangent_trace [Fintype ι] (N : ι → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) : Matrix.trace (adjointFrameTangent N U) = (Matrix.trace (U * adjointTraceMatrix N)).re := by
  classical
  calc
    Matrix.trace (adjointFrameTangent N U) =
        ∑ i : ι, realFrameEntry (N i) (U * N i - N i * U) := by
          simp only [Matrix.trace, Matrix.diag_apply, adjointFrameTangent,
            Matrix.of_apply]
    _ = ∑ i : ι, (Matrix.trace (U * (N i * (N i)ᴴ - (N i)ᴴ * N i))).re := by
          apply Finset.sum_congr rfl
          intro i hi
          exact adjointFrame_diagonal U (N i)
    _ = (Matrix.trace (U * adjointTraceMatrix N)).re := by
          unfold adjointTraceMatrix
          rw [Finset.mul_sum, frame_trace_sum]

end BMSZ.Theory.LeviExtension
