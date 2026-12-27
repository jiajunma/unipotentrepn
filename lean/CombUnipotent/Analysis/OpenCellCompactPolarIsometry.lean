import CombUnipotent.Analysis.OpenCellCompactPolarFactor

/-! # An isometric representative preserving extra operators -/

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
variable {l : E →ₗᵢ[ℝ] D} {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  {u : E →ₗ[ℝ] D}

theorem gram_commute (hl : ∀ i x, l (a i x) = b i (l x))
    (ht : ∀ i, ∃ j, ∀ x y, ⟪x,b i y⟫_ℝ = ⟪b j x,y⟫_ℝ)
    (hu : ∀ i x, u (a i x) = b i (u x)) (i : I) (x : E) :
    gram u (a i x) = a i (gram u x) := by
  obtain ⟨j,hj⟩ := ht i
  apply ext_inner_left ℝ
  intro y
  rw [gram_inner,hu,hj,← hu,← gram_inner,← l.inner_map_map,← l.inner_map_map y,
    hl,hl,hj]

theorem normalize (hl : ∀ i x, l (a i x) = b i (l x))
    (ht : ∀ i, ∃ j, ∀ x y, ⟪x,b i y⟫_ℝ = ⟪b j x,y⟫_ℝ)
    (hu : ∀ i x, u (a i x) = b i (u x)) (hi : Function.Injective u) :
    ∃ w : E →ₗᵢ[ℝ] D, (∀ i x, w (a i x) = b i (w x)) ∧ ∀ x, ∃ y, w x = u y := by
  obtain ⟨A,hA,hc⟩ := gram_equiv u hi
  let W := u.comp A.symm.toLinearMap
  have he (x : E) : W (A x) = u x := by simp [W]
  have hW (x y) : ⟪W x,W y⟫_ℝ = ⟪x,y⟫_ℝ := by
    obtain ⟨x,rfl⟩ := A.surjective x
    obtain ⟨y,rfl⟩ := A.surjective y
    rw [he,he,hA]
  refine ⟨W.isometryOfInner hW,?_,fun x ↦ ⟨A.symm x,rfl⟩⟩
  intro i x
  obtain ⟨x,rfl⟩ := A.surjective x
  change W (a i (A x)) = b i (W (A x))
  rw [← hc _ (gram_commute hl ht hu i),he,he,hu]

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
