import CombUnipotent.Analysis.OpenCellCompactSiegelEmbedded

/-! # Compression to the middle factor detects the full Levi image -/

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
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
variable {K : Type*} [Group K] {i : K →* J}
open ContinuousLinearMap
variable (Y : Gram.Witt Q A B Z)

def extendMiddle (f : U →L[ℝ] U) : D →L[ℝ] D :=
  let l := Y.j.toContinuousLinearMap
  l.comp (f.comp (adjoint l)) + (1 - l.comp (adjoint l))

omit [FiniteDimensional ℝ Z] in
theorem extend_apply (f : U →L[ℝ] U) (x : D) :
    extendMiddle Y f x = Y.j (f (adjoint Y.j.toContinuousLinearMap x)) +
      (x - Y.j (adjoint Y.j.toContinuousLinearMap x)) := rfl

omit [FiniteDimensional ℝ Z] in
theorem extend_inclusion (f : U →L[ℝ] U) (x : U) : extendMiddle Y f (Y.j x) = Y.j (f x) := by
  rw [extend_apply,Gram.left_inverse,sub_self,add_zero]

omit [FiniteDimensional ℝ Z] in
theorem extend_orthogonal (f : U →L[ℝ] U) (z : Z) : extendMiddle Y f (Y.l z) = Y.l z := by
  rw [extend_apply,Gram.adjoint_zero Y.j (Y.orth z),map_zero,map_zero,zero_add,sub_zero]

omit [FiniteDimensional ℝ Z] in
theorem extend_action (g : G) : extendMiddle Y (A g) = B (m g) := by
  apply ContinuousLinearMap.ext
  intro x
  let u := adjoint Y.j.toContinuousLinearMap x
  have hz (v : U) : ⟪x - Y.j u,Y.j v⟫_ℝ = 0 := by
    rw [inner_sub_left,Y.j.inner_map_map]
    exact sub_eq_zero.mpr (adjoint_inner_left Y.j.toContinuousLinearMap v x).symm
  rw [extend_apply,← Y.middle]
  change B _ (Y.j u) + (x-Y.j u) = _
  rw [← Y.split g _ hz,← map_add,add_sub_cancel]

omit [FiniteDimensional ℝ Z] in
theorem middle_iff (hY : Stabilizers Y i₁ j₁) (f : U →L[ℝ] U) :
    f ∈ Set.range A ↔ extendMiddle Y f ∈ Set.range B := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨m g,(extend_action Y g).symm⟩
  · rintro ⟨h,hh⟩
    have hp := hY.flag h (fun z ↦ ⟨z, by rw [hh,extend_orthogonal]⟩)
    obtain ⟨g,r,hr,n,hn,e⟩ := Q.levi h hp
    obtain ⟨s,hs⟩ := (Q.subgroup _).mpr ⟨r,hr,n,hn,rfl⟩
    refine ⟨g,ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hh (Y.j x)
    obtain ⟨z,hz⟩ := Y.translate s x
    rw [e,mul_assoc,hs,map_mul,mul_def,comp_apply,hz,map_add,Y.middle,Y.split _ _ (Y.orth z),
      extend_inclusion] at hx
    have he := congrArg (adjoint Y.j.toContinuousLinearMap) hx
    rw [map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth z),add_zero,Gram.left_inverse] at he
    exact he

omit [FiniteDimensional ℝ Z] in
theorem closed_middle (hY : Stabilizers Y i₁ j₁) (h : IsClosed (Set.range B)) :
    IsClosed (Set.range A) := by
  rw [show Set.range A = (extendMiddle Y) ⁻¹' Set.range B from Set.ext (middle_iff Y hY)]
  exact h.preimage ((continuous_const.clm_comp
    (continuous_id.clm_comp continuous_const)).add continuous_const)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
