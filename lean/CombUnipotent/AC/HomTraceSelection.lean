import CombUnipotent.AC.HomPoints

/-! # Dual basis indices for the signed trace convention -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- The coefficient matrix of a trace entry is the original matrix unit. -/
theorem trace_selection {n : ℕ} (i j a b : Fin n) :
  readEntry i j (Matrix.toLin' (Matrix.single b a (1 : ℂ))) =
        if i = a ∧ j = b then 1 else 0 := by
  change (Matrix.toLin' (Matrix.single b a (1 : ℂ)) (Pi.single i (1 : ℂ))) j = _
  rw [Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, Matrix.single_apply,
    eq_comm, and_comm]

end BMSZ.AC.TypeA.HomSymbol
