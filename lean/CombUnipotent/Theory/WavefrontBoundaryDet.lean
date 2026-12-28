import CombUnipotent.Theory.WavefrontBoundaryUniform
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # An ambient determinant for an endomorphism with tangential displacement -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

theorem det_id_add_comp (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.id + A.comp B) = LinearMap.det (LinearMap.id + B.comp A) := by
  let e := finBasis ℝ E
  let d := finBasis ℝ F
  rw [← LinearMap.det_toMatrix d,← LinearMap.det_toMatrix e,map_add,map_add,
    LinearMap.toMatrix_id,LinearMap.toMatrix_id,LinearMap.toMatrix_comp d e d,
    LinearMap.toMatrix_comp e d e,Matrix.det_one_add_mul_comm]

omit [FiniteDimensional ℝ E] in
theorem displacement_mem {p : Submodule ℝ E} {L : Module.End ℝ E}
    (h : ∀ v, L v - v ∈ p) : ∀ v ∈ p, L v ∈ p := by
  intro v hv
  simpa only [sub_add_cancel] using p.add_mem (h v) hv

theorem det_restrict_displacement {p : Submodule ℝ E} {L : Module.End ℝ E}
    (h : ∀ v, L v - v ∈ p) :
    LinearMap.det (L.restrict (displacement_mem h)) = LinearMap.det L := by
  let B := (L - LinearMap.id).codRestrict p h
  have h₁ : L.restrict (displacement_mem h) = LinearMap.id + B.comp p.subtype := by
    ext v
    change L v.val = v.val + (L v.val - v.val)
    abel
  have h₂ : L = LinearMap.id + p.subtype.comp B := by
    ext v
    change L v = v + (L v - v)
    abel
  rw [h₁,det_id_add_comp B p.subtype,← h₂]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
