import CombUnipotent.Howe.PairNativeColumns
import CombUnipotent.Analysis.OpenCellCompactTranspose

/-!
# Finite rank of the adjoint compact average

A nondegenerate pairing with an admissible smooth representation
controls the rank on its partner even before any length assertion
has been made about that partner.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary BMSZ.Howe
open MeasureTheory OpenCell.Frechet QuotientDual

attribute [local instance] dk_compact dk_count dk_open dk_left dk_finite dk_right dk_inv

namespace Duality
variable {A : ClassicalGroup} {d : A.CoverData} {X U : Action A.G}
  {J : Pairing X.V U.V} (hx : CasselmanWallach d (operators X))
  (hu : SmoothModerate A (operators U)) (b : QuotientDual.Paired (operators X) (operators U) J)

include hx hu b

theorem adjoint_admissible : Admissible A.dk A.native.K.subtype (operators U) := by
  have := hu.poly
  have := hu.count
  let : UniformSpace U.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup U.V := isUniformAddGroup_of_addCommGroup
  have := hu.complete
  exact OpenCell.Compact.admissible_opposite b hx.admissible
    (accepts_compact (fun u ↦ (hu.strong u).comp continuous_subtypeVal))

theorem adjoint_functional {κ : A.native.K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ)
    (L : U.V →L[ℂ] ℂ) :
    ∃ x, ∀ u, J x u = ∫ k, κ k * L (operators U k.val⁻¹ u) ∂A.dk := by
  obtain ⟨S,hS,ha⟩ := adjoint_admissible hx hu b κ hc hf
  obtain ⟨z,hz⟩ := (OpenCell.Compact.flip_paired b).interpolate S L.toLinearMap
  obtain ⟨R,_,hr⟩ := forward_average hx hc hf
  refine ⟨R z,fun u ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := ha u
  let M : U.V →L[ℂ] ℂ := ⟨J z,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let N : X.V →L[ℂ] ℂ := ⟨J.flip u,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have h : M v = L v := hz v hv
  change N (R z) = _
  refine Eq.trans ?_ (he L)
  rw [← h,he M,(hr z N).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change N (κ k • operators X k.val z) = κ k * M (operators U k.val⁻¹ u)
  rw [map_smul]
  change κ k * J (operators X k.val z) u = κ k * J z (operators U k.val⁻¹ u)
  rw [b.adjoint,inv_inv]

end Duality
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
