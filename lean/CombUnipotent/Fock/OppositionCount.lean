import CombUnipotent.Fock.OppositionRecursion
import CombUnipotent.Unitary.Construction

/-! # Theorem 12.5 with conjugated second embedding and the printed branch -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

open BMSZ.TypeA BMSZ.Orbit BMSZ.TypeA.Induction UnitaryLift

namespace Context

variable {D : LocalData} [hUnitaryTensors : Fact (LocalData.UnitaryTensorsOn D)]
  [hUnitaryOrigin : Fact (LocalData.UnitaryOriginOn D)]
  [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
  [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hUnitaryDuality : Fact (LocalData.UnitaryDualityOn D)]
  [hUnitaryTheta : Fact (LocalData.UnitaryThetaOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)] {C : Data} (S : Context C)
    (h : C ∈ D.unitaryLifts) (hM : C.M ∈ D.unitarySystems)
    {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}
    {P : A.Unitary hs cv pq} (hP : A.Problem.unitary P ∈ D.typeA)
    (hg : TypeA.Good cv xs) (same : P.model.U = C.Packet (cv,pq) xs)

include hP same in
theorem thm_12_5 (hmvw : S.OrdinaryMVW) :
    S.coordinates.alternate.Printed ∧
    Function.Bijective (S.construct (Data.inputs h hM) hs P.positive hg pq) ∧
    ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  obtain ⟨hfin,hc⟩ := Data.packet_count hP same hg
  exact S.bijective _ _ _ _ _ hmvw hfin hc

end Context

end BMSZ.UnitaryFock.Opposition
