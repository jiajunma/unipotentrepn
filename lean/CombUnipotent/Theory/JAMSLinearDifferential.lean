import CombUnipotent.Theory.JAMSLinearSpans
import CombUnipotent.Theory.JAMSDifferentialUnique

/-! # The differential and the special test on the two original linear groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups

theorem real_differential_unique {n : ℕ} {X : Action (RealGL n)} [PolynormableSpace ℂ X.V] {d e :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates realMatrix X d) (he :
    Differentiates realMatrix X e) :
    d = e := by exact differential_unique hd he (real_spans n)

theorem real_special_iff {n : ℕ} {X : Action (RealGL n)} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hd : Differentiates realMatrix X d) (xs : DualPart) :
    SpecialA realMatrix xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW realMatrix X d ∧ Killed
      (linearValues xs) d := by exact specialA_iff_differential hd (real_spans n) xs

theorem quaternion_differential_unique {n : ℕ} {X : Action (QuaternionGL n)} [PolynormableSpace ℂ
    X.V] {d e : Family.linear.U (n+n) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates quaternionMatrix
    X d) (he : Differentiates quaternionMatrix X e) :
    d = e := by
  exact differential_unique hd he (quaternion_spans n)

theorem quaternion_special_iff {n : ℕ} {X : Action (QuaternionGL n)} {d : Family.linear.U (n+n)
    →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates quaternionMatrix X d) (xs : DualPart) :
    SpecialA quaternionMatrix xs X ↔ Valid .A (n+n) xs ∧ X.Simple ∧ TypeACW quaternionMatrix X d
      ∧ Killed (linearValues xs) d := by exact specialA_iff_differential hd (quaternion_spans n) xs

end BMSZ.Theory.Paper.JAMS.Family
