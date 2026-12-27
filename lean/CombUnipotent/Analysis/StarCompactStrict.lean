import CombUnipotent.Analysis.StarCompactSubspace
import CombUnipotent.Analysis.OpenCellGeometryOpen

/-! # Closed intertwiners between Fréchet spaces are strict -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual


variable {X Y : Type*}
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [FirstCountableTopology X] [ContinuousSMul ℂ X] [CompleteSpace X]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [FirstCountableTopology Y] [ContinuousSMul ℂ Y] [CompleteSpace Y] [T2Space Y]

theorem strict_of_closed {d : X →L[ℂ] Y} (hi : Function.Injective d)
    (hc : IsClosed (Set.range d)) : IsClosedEmbedding d := by
  have : CompleteSpace d.range := hc.isComplete.completeSpace_coe
  have : FirstCountableTopology d.range :=
    TopologicalSpace.firstCountableTopology_induced _ Y Subtype.val
  have : IsUniformAddGroup d.range := .comap d.range.toAddSubgroup.subtype
  have : BaireSpace d.range := OpenCell.frechet_baire _
  let e := d.rangeRestrict
  have hs : Function.Surjective e := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have ht : Function.Injective e := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have he : IsEmbedding e :=
    (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨e.continuous,ht,OpenCell.open_of_surjective e hs⟩).isEmbedding
  exact ⟨(hc.isClosedEmbedding_subtypeVal.isEmbedding.comp he),hc⟩
end BMSZ.Analysis.StarExact
