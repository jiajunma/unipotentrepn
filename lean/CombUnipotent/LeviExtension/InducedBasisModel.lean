import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

/-- The tuple of defining entries, with the column index first for the trace. -/
def radicalEuclidean (κ : Type) [Fintype κ] :
    Matrix κ κ ℂ →ₗ[ℝ] EuclideanSpace ℂ (κ × κ) where
  toFun A := WithLp.toLp 2 (fun p : κ × κ => A p.2 p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Theory.LeviExtension
