import CombUnipotent.Theory.JAMSDifferentialUnique
import CombUnipotent.Theory.JAMSUnitarySpans

/-! # The unique differential for the unitary group and its double cover -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups

theorem unitary_differential_unique {cv : Bool} {s : BMSZ.Orbit.Signs} {X : Action
    (BMSZ.Theory.Paper.JAMS.Unitary cv s)} [PolynormableSpace ℂ X.V] {d e : Family.linear.U
    (s.1+s.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (he : Differentiates
    unitaryMatrix X e) :
    d = e := by exact differential_unique hd he (unitary_spans cv s)

theorem unitary_special_iff {cv : Bool} {s : BMSZ.Orbit.Signs} {X : Action
    (BMSZ.Theory.Paper.JAMS.Unitary cv s)} {d : Family.linear.U (s.1+s.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d) (xs : DualPart) :
    SpecialUnitary cv s xs X ↔ (Valid .A (s.1+s.2) xs ∧ X.Simple ∧ TypeACW unitaryMatrix X d ∧
      Killed (linearValues xs) d) ∧ (TypeAPacket.unitary (MulEquiv.refl
      (BMSZ.Theory.Paper.JAMS.Unitary cv s))).Genuine X := by
  unfold SpecialUnitary
  rw [specialA_iff_differential hd (unitary_spans cv s) xs]

end BMSZ.Theory.Paper.JAMS.Family
