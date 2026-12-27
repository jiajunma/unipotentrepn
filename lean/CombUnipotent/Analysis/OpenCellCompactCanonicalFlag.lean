import CombUnipotent.Analysis.OpenCellCompactExtensionCoordinateTheorem

/-! # A canonical flag quotient from compact representatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Iwasawa
variable {J K : Type*} [Group J] [Group K]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace K] [CompactSpace K]
  {P : Subgroup J} {i : K →* J}

def project (P : Subgroup J) (x : J) : J ⧸ P := QuotientGroup.mk x⁻¹

omit [TopologicalSpace J] [IsTopologicalGroup J] in
theorem project_eq (x y : J) : project P x = project P y ↔ x*y⁻¹ ∈ P := by
  simp only [project,QuotientGroup.eq,inv_inv]

theorem hausdorff (hP : IsClosed (P : Set J)) : T2Space (J ⧸ P) := by
  rw [t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk (N := P))]
  simp only [QuotientGroup.eq]
  exact hP.preimage (continuous_fst.inv.mul continuous_snd)

def factor (P : Subgroup J) (i : K →* J) (x : P × K) : J := x.1 * i x.2

omit [CompactSpace K] in
theorem factor_continuous (P : Subgroup J) (hi : Continuous i) : Continuous (factor P i) :=
  (continuous_subtypeVal.comp continuous_fst).mul (hi.comp continuous_snd)

theorem factor_closed (hP : IsClosed (P : Set J)) (hi : Continuous i) :
    IsClosedMap (factor P i) := by
  let u : J × K ≃ₜ J × K := {
    toFun z := (z.1*i z.2,z.2)
    invFun z := (z.1*(i z.2)⁻¹,z.2)
    left_inv := fun z ↦ Prod.ext (mul_inv_cancel_right _ _) rfl
    right_inv := fun z ↦ Prod.ext (inv_mul_cancel_right _ _) rfl
    continuous_toFun := (continuous_fst.mul (hi.comp continuous_snd)).prodMk continuous_snd
    continuous_invFun := (continuous_fst.mul (hi.comp continuous_snd).inv).prodMk continuous_snd }
  exact isClosedMap_fst_of_compactSpace.comp (u.isClosedMap.comp
    (hP.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap)

variable (hP : IsClosed (P : Set J)) (hi : Continuous i)
    (h : ∀ x : J, ∃ t : P, ∃ k, x = t * i k)

include h in
omit [IsTopologicalGroup J] [TopologicalSpace J] [TopologicalSpace K] [CompactSpace K] in
theorem factor_onto : Function.Surjective (factor P i) := by
  intro x
  obtain ⟨t,k,ht⟩ := h x
  exact ⟨(t,k),ht.symm⟩

include h in
omit [IsTopologicalGroup J] [TopologicalSpace J] [TopologicalSpace K] [CompactSpace K] in
theorem project_onto : Function.Surjective (project P ∘ i) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨t,k,ht⟩ := h x⁻¹
  refine ⟨k,?_⟩
  have he : project P x⁻¹ = project P (i k) := by
    rw [project_eq,ht,mul_inv_cancel_right]
    exact t.prop
  simpa only [Function.comp_apply,project,inv_inv] using he.symm

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
