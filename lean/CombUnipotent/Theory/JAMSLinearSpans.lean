import CombUnipotent.Theory.JAMSTangentSpan
import CombUnipotent.Theory.JAMSQuaternionPaths

/-! # Full real and quaternionic tangent spans -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_spans (n : ℕ) :
    spansLie Family.linear (realMatrix (n := n)) := by
  exact spans_two_directions (real_tangent_full (n := n) (fun A ↦ real_matrix_direction (n := n) A))

theorem quaternion_spans (n : ℕ) :
    spansLie Family.linear (quaternionMatrix (n := n)) := by
  apply spans_two_directions
  exact quaternion_tangent_full (n := n) (quaternion_matrix_direction (n := n))

end BMSZ.Theory.Paper.JAMS.Family
