import CombUnipotent.Analysis.OpenCellCompactCayleyTangent

/-! # The derivative of the product of transverse germs -/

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
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley

theorem clm_product {N W : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f g : N → (W →L[ℝ] W)) (df dg : N →L[ℝ] (W →L[ℝ] W))
    (hf : HasStrictFDerivAt f df 0) (hg : HasStrictFDerivAt g dg 0)
    (h₁ : f 0 = 1) (h₂ : g 0 = 1) :
    HasStrictFDerivAt (f*g) (df+dg) 0 := by
  have hd := ((compL ℝ W W W).comp_hasStrictFDerivAt hf).clm_apply hg
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change (f 0).comp (dg x) + (df x).comp (g 0) = df x + dg x
  rw [h₁,h₂,← ContinuousLinearMap.mul_def,← ContinuousLinearMap.mul_def,one_mul,mul_one,add_comm]

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {L₀ : N →L[ℝ] (D →L[ℝ] D)}
  {L₁ : N →L[ℝ] ((U × D) →L[ℝ] (U × D))}
  {u : N → H} {v : N → P}
  (hd₁ : HasStrictFDerivAt ((T.comp P.subtype) ∘ v) L₁ 0)
  (hd₀ : HasStrictFDerivAt (B ∘ u) L₀ 0)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
include R hd₀ in
theorem right_deriv :
    HasStrictFDerivAt (fun x ↦ T (b (u x))) ((embed U D).comp L₀) 0 := by
  have he : (fun x ↦ T (b (u x))) = (fun _ ↦ 1) + ((embed U D) ∘ ((B ∘ u)-(fun _ ↦ 1))) := by
    funext x
    apply ContinuousLinearMap.ext
    rintro ⟨z,y⟩
    rw [R.right]
    change (z,B (u x) y) = (z,y)+(0,B (u x) y-y)
    exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  rw [he]
  have hd := hd₀.sub (hasStrictFDerivAt_const 1 _)
  rw [sub_zero] at hd
  simpa only [zero_add] using (hasStrictFDerivAt_const 1 _).add
    ((embed U D).comp_hasStrictFDerivAt hd)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
include R hd₀ hd₁ in
theorem product_deriv (hu : u 0 = 1) (hv : v 0 = 1) :
    HasStrictFDerivAt (T ∘ (fun z ↦ (v z : J) * b (u z))) (L₁ + (embed U D).comp L₀) 0 := by
  have he : (T ∘ (fun z ↦ (v z : J) * b (u z))) =
      ((T.comp P.subtype) ∘ v) * (fun x ↦ T (b (u x))) := funext fun _ ↦ map_mul _ _ _
  rw [he]
  refine clm_product (N := N) (W := U × D) _ _ _ _ hd₁ (right_deriv R hd₀) ?_ ?_
  · rw [Function.comp_apply,hv,map_one]
  · simp [hu]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
