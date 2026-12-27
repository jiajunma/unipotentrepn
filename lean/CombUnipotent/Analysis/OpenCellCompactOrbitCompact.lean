import CombUnipotent.Analysis.OpenCellCompactOrbitGraph

/-! # Compactness of the stabilizer in the transitive subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable (R : Diagonal Y P T a b)
include R

omit [FiniteDimensional ℝ Z] in
theorem short {z : X × G} (h : lift a b j z ∈ P) (u : U) :
    ‖A z.2⁻¹ u‖ ≤ ‖u‖ := by
  obtain ⟨w,t,e⟩ := (R.flag _).mp h u 0
  simp only [plane,lift,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
    R.right,R.left,map_zero,add_zero,Prod.mk.injEq] at e
  have hh : ContinuousLinearMap.adjoint Y.j.toContinuousLinearMap (B (j z.1) (Y.j u)) = w := by
    rw [e.2,map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth t),add_zero]
  rw [e.1,← hh]
  exact (Gram.short_adjoint _ _).trans
    ((Y.compact _ _).trans (Y.j.norm_map u).le)

omit [FiniteDimensional ℝ Z] in
theorem compact [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G]
    [TopologicalSpace L] [CompactSpace L]
    (C : Stabilizers Y i₁ j₁) (hc : Continuous i₁) :
    SmallStabilizer P a b j := by
  refine ⟨Set.univ ×ˢ Set.range i₁,isCompact_univ.prod (isCompact_range hc),fun z hz ↦
    ⟨Set.mem_univ _,C.compact _ (Y.blocks.isometry ?_ (R.short hz))⟩⟩
  have e : lift a b j z⁻¹ = (lift a b j z)⁻¹ := by
    simp only [lift,Prod.fst_inv,Prod.snd_inv,mul_inv_rev,inv_inv,map_inv]
    exact (R.commute _ _).inv_right.eq
  have hi : lift a b j z⁻¹ ∈ P := e.symm ▸ P.inv_mem hz
  simpa only [Prod.snd_inv,inv_inv] using R.short hi

end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
