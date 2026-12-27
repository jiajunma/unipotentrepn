import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # One reflection normally generates a real orthogonal factor -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem conjugate (v : W) (hv : ‖v‖ = 1) (w : W) (hw : w ≠ 0) :
    ∃ g : W ≃ₗᵢ[ℝ] W, (ℝ ∙ w)ᗮ.reflection = g * (ℝ ∙ v)ᗮ.reflection * g⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  let g := (ℝ ∙ (v-u))ᗮ.reflection
  have hg : g v = u := reflection_sub (hv.trans hu.symm)
  have he : (ℝ ∙ v)ᗮ.map (g.toLinearEquiv : W →ₗ[ℝ] W) = (ℝ ∙ w)ᗮ := by
    rw [map_orthogonal_equiv,map_span,Set.image_singleton]
    change (ℝ ∙ g v)ᗮ = _
    rw [hg,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) w]
  refine ⟨g,?_⟩
  exact (congrArg (fun L : Submodule ℝ W ↦ L.reflection) he.symm).trans
    (reflection_map g (ℝ ∙ v)ᗮ)

theorem generate (N : Subgroup (W ≃ₗᵢ[ℝ] W))
    (normal : ∀ x ∈ N, ∀ g, g*x*g⁻¹ ∈ N)
    (v : W) (hv : ‖v‖ = 1) (h : (ℝ ∙ v)ᗮ.reflection ∈ N) : N = ⊤ := by
  apply top_unique
  rw [← LinearIsometryEquiv.reflections_generate]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,rfl⟩
  change (ℝ ∙ w)ᗮ.reflection ∈ N
  by_cases hw : w = 0
  · have ht : (ℝ ∙ w)ᗮ.reflection = 1 := by
      ext x
      exact reflection_mem_subspace_eq_self (by simp [hw])
    rw [ht]
    exact N.one_mem
  obtain ⟨g,hg⟩ := conjugate v hv w hw
  rw [hg]
  exact normal _ h g

end BMSZ.Theory.FinePhase
