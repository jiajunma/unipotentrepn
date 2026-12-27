import CombUnipotent.Analysis.OpenCellCompactPolarSpectrum

/-! # Equivariant Euclidean normalization of an injective map -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

def gram (u : E →ₗ[ℝ] D) := (LinearMap.adjoint u).comp u

theorem gram_inner (u : E →ₗ[ℝ] D) (x y) : ⟪x,gram u y⟫_ℝ = ⟪u x,u y⟫_ℝ :=
  u.adjoint_inner_right _ _

theorem gram_sqrt (u : E →ₗ[ℝ] D) :
    ∃ A : E →ₗ[ℝ] E, (∀ x y, ⟪A x,A y⟫_ℝ = ⟪u x,u y⟫_ℝ) ∧
      ∀ r : E →ₗ[ℝ] E, (∀ x, gram u (r x) = r (gram u x)) → ∀ x, A (r x) = r (A x) := by
  have hs : (gram u).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self u
  let b := hs.eigenvectorBasis rfl
  let w := hs.eigenvalues rfl
  have he (i) : gram u (b i) = w i • b i := hs.apply_eigenvectorBasis rfl i
  have hw (i) : 0 ≤ w i := by
    have h : 0 ≤ ⟪b i,gram u (b i)⟫_ℝ := by rw [gram_inner]; exact real_inner_self_nonneg
    rwa [he,real_inner_smul_right,b.inner_eq_one,mul_one] at h
  let A := diagonal b (Real.sqrt ∘ w)
  have he' (i) : A (b i) = Real.sqrt (w i) • b i := diagonal_apply _ _ _
  have hAA : A.comp A = gram u := by
    apply b.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis,LinearMap.comp_apply,he',map_smul,he',smul_smul,
      Real.mul_self_sqrt (hw i),he]
  refine ⟨A,fun x y ↦ ?_,fun r hr ↦ ?_⟩
  · exact ((diagonal_isSymmetric b (Real.sqrt ∘ w)) x (A y)).trans (by
      change ⟪x,(A.comp A) y⟫_ℝ = _
      rw [hAA,gram_inner])
  · suffices A.comp r = r.comp A from fun x ↦ LinearMap.congr_fun this x
    apply b.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis,LinearMap.comp_apply,LinearMap.comp_apply,he',map_smul]
    exact diagonal_on_eigenspace b w Real.sqrt hs he (by rw [hr,he,map_smul])

theorem gram_equiv (u : E →ₗ[ℝ] D) (hu : Function.Injective u) :
    ∃ A : E ≃ₗ[ℝ] E, (∀ x y, ⟪A x,A y⟫_ℝ = ⟪u x,u y⟫_ℝ) ∧
      ∀ r : E →ₗ[ℝ] E, (∀ x, gram u (r x) = r (gram u x)) → ∀ x, A (r x) = r (A x) := by
  obtain ⟨A,hA,hc⟩ := gram_sqrt u
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hu
    rw [map_zero,← inner_self_eq_zero (𝕜 := ℝ),← hA,hx,inner_zero_left]
  exact ⟨LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,hA,hc⟩

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
