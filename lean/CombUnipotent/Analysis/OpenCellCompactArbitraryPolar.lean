import CombUnipotent.Analysis.OpenCellCompactArbitraryLinear

/-! # Orthogonalizing an extension while preserving its prescribed subspace -/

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


variable (l : E →ₗᵢ[ℝ] D) (L : D →ₗ[ℝ] D)
  (he : ∀ x y, ⟪L (l x),L y⟫_ℝ = ⟪l x,y⟫_ℝ)

def project := l.toLinearMap.comp (LinearMap.adjoint l.toLinearMap)

theorem project_fixed (x) : project l (l x) = l x := by
  have hh : LinearMap.adjoint l.toLinearMap (l x) = x := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    exact l.inner_map_map _ _
  exact congrArg l hh

theorem project_pair (x y) : ⟪x,project l y⟫_ℝ = ⟪project l x,y⟫_ℝ := by
  rw [project,LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

include he in
theorem gram_project (x) : gram L (project l x) = project l (gram L x) := by
  apply ext_inner_left ℝ
  intro y
  rw [gram_inner,project_pair l y (gram L x),gram_inner,real_inner_comm (L (project l x))]
  have hm (u v) : ⟪L (project l u),L v⟫_ℝ = ⟪project l u,v⟫_ℝ := he _ _
  rw [hm,hm,← project_pair,real_inner_comm]

include he in
theorem polar (hi : Function.Injective L) :
    ∃ k : D ≃ₗᵢ[ℝ] D, (∀ x, ∃ y, k (l x) = L (l y)) ∧
      ∀ b c : D →ₗ[ℝ] D, (∀ x y, ⟪x,b y⟫_ℝ = ⟪c x,y⟫_ℝ) →
        (∀ x, L (b x) = b (L x)) → (∀ x, L (c x) = c (L x)) →
          ∀ x, k (b x) = b (k x) := by
  obtain ⟨A,hA,hc⟩ := gram_equiv L hi
  let f := A.symm.toLinearMap
  let W := L.comp f
  have hW (x y) : ⟪W x,W y⟫_ℝ = ⟪x,y⟫_ℝ := by
    change ⟪L (A.symm x),L (A.symm y)⟫_ℝ = _
    rw [← hA,A.apply_symm_apply,A.apply_symm_apply]
  have hS : Function.Surjective W := LinearMap.injective_iff_surjective.mp
    (hi.comp A.symm.injective)
  let k := LinearIsometryEquiv.ofSurjective (W.isometryOfInner hW) hS
  have hf (r : D →ₗ[ℝ] D) (hr : ∀ x, gram L (r x) = r (gram L x)) (x) :
      f (r x) = r (f x) := by
    change A.symm (r x) = r (A.symm x)
    apply A.injective
    rw [A.apply_symm_apply,hc r hr,A.apply_symm_apply]
  refine ⟨k,?_,?_⟩
  · intro x
    have h := hf (project l) (gram_project l L he) (l x)
    rw [project_fixed] at h
    exact ⟨_,congrArg L h⟩
  · intro b c ht hb hc' x
    have hg (y) : gram L (b y) = b (gram L y) := by
      apply ext_inner_left ℝ
      intro z
      rw [gram_inner,hb,ht,ht,gram_inner,hc']
    change L (f (b x)) = b (L (f x))
    rw [hf b hg,hb]

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
