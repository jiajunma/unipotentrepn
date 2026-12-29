import CombUnipotent.Symmetric.MarkedMatrixUnit
import Mathlib.Data.Complex.Basic

/-! # The real expanding direction in a pair of opposite root spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)

/-- In an adapted basis with normalized vectors, interchange two selected
vectors and kill their coordinate complement. -/
def exchange (i j : Fin n) : End ℂ V := matrixUnit B i j + matrixUnit B j i

theorem exchange_flip (i j : Fin n) : exchange B i j = exchange B j i := add_comm _ _

end BMSZ.Counting.Symmetric.Marked.Cartan
