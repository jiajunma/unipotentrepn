import CombUnipotent.Theory.JAMSRootHalfSum
import CombUnipotent.Theory.JAMSMatrixVerma
import CombUnipotent.Theory.JAMSNeutralEvaluation

/-! # The original highest weight relations in each classical size -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical

theorem classical_verma {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl : l.length =
    n / 2) :
    (matrixRoots f n).relations (neutralFunctional f n l) = f.verma n l := by
  refine matrix_verma l (matrixRoots f n) (neutralFunctional f n l) ?_
  intro H
  change neutralFunctional f n l H - (matrixRoots f n).rho H = Family.weight l H.val
  rw [neutral_weight_split hc l hl H, rho_eq_slots hc H]

end BMSZ.Theory.Paper.JAMS.Family
