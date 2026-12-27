import CombUnipotent.Analysis.OpenCellCompactQuadraticExtend

/-! # The realification of (4.3) is connected in type C -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
open BMSZ.Analysis.Symplectic
open scoped InnerProductSpace
variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Adapted C l) (hd : C.d = -1)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (e : V ≃ₗ[ℝ] U)

def asReal (X : Module.End ℂ V) : U →L[ℝ] U :=
  (e.toLinearMap.comp ((X.restrictScalars ℝ).comp e.symm.toLinearMap)).toContinuousLinearMap

theorem asReal_apply (X : Module.End ℂ V) (v : V) : asReal e X (e v) = e (X v) := by
  change e (X (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem continuous_real : Continuous (asReal e ∘ complexify D) := by
  apply continuous_clm_apply.mpr
  intro u
  obtain ⟨z,rfl⟩ := e.surjective u
  obtain ⟨x,y,rfl⟩ := D.decompose z
  simp only [Function.comp_apply,asReal_apply,map_add,map_smul,complexify_vec]
  let v := ((D.e.toLinearMap.restrictScalars ℝ).comp inc)
  let j : Module.End ℝ V := (Complex.I • (1:Module.End ℂ V)).restrictScalars ℝ
  have h₁ : Continuous fun L : Phase l →L[ℝ] Phase l ↦ e (D.vec (L x)) :=
    (e.toLinearMap.comp v).continuous_of_finiteDimensional.comp
      (continuous_id.clm_apply continuous_const)
  have h₂ : Continuous fun L : Phase l →L[ℝ] Phase l ↦ e (Complex.I • D.vec (L y)) :=
    (e.toLinearMap.comp (j.comp v)).continuous_of_finiteDimensional.comp
      (continuous_id.clm_apply continuous_const)
  exact h₁.add h₂

def classicalImage (C : ClassicalSpace V) := Set.range (fun g : C.realGroup ↦ asReal e g.val.toLinearMap)

include hd in
theorem classical_connected [FiniteDimensional ℂ V] (hε : C.ε = -1) :
    IsPreconnected (classicalImage e C) := by
  obtain ⟨F⟩ := Fixed.adapted (by rw [hε,hd]; norm_num) hd
    (show 2*C.gradingSignature.1 = Module.finrank ℂ V by
      have := C.gradingSignature_eq_of_d_neg hd
      have := C.gradingSignature_sum
      omega)
  unfold classicalImage
  apply connected_image (phaseForm _) phase_alt phase_nd _ _ (continuous_real F e)
  ext A
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,phase_mem F hd g,congrArg (asReal e) (complexify_action F g)⟩
  · rintro ⟨L,hL,rfl⟩
    obtain ⟨g,hg⟩ := complexify_lift F hd hL
    exact ⟨g,congrArg (asReal e) hg⟩
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
