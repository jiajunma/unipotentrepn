import CombUnipotent.Analysis.OpenCellCompactOrbitFlag

/-! # The two character restrictions on the ambient isotropic space -/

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

private theorem det_triangular (e : U × Z →ₗ[ℝ] U × Z)
    (h : ∀ x, (e x).1 = x.1) :
    e.det = ((LinearMap.snd ℝ U Z).comp (e.comp (LinearMap.inr ℝ U Z))).det := by
  let u := Module.Free.chooseBasis ℝ U
  let z := Module.Free.chooseBasis ℝ Z
  let a := (LinearMap.snd ℝ U Z).comp (e.comp (LinearMap.inl ℝ U Z))
  let b := (LinearMap.snd ℝ U Z).comp (e.comp (LinearMap.inr ℝ U Z))
  have he : LinearMap.toMatrix (u.prod z) (u.prod z) e =
      Matrix.fromBlocks (LinearMap.toMatrix u u LinearMap.id) 0
        (LinearMap.toMatrix u z a) (LinearMap.toMatrix z z b) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix,a,b,h,Finsupp.single_apply,eq_comm]
  rw [← LinearMap.det_toMatrix (u.prod z),he,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_id,one_mul,LinearMap.det_toMatrix]

variable (M : Diagonal Y P T a b)
include M

theorem small_det (s : S) :
    (planeEnd Y T (b (η s))).det = (Gram.restriction Y.l (B (η s))).det := by
  rw [det_triangular _ (fun x ↦ by
    change (T (b (η s)) (x.1,Y.j x.1 + Y.l x.2)).1 = x.1
    rw [M.right])]
  have h : (LinearMap.snd ℝ U Z).comp
      ((planeEnd Y T (b (η s))).comp (LinearMap.inr ℝ U Z)) =
      (Gram.restriction Y.l (B (η s))).toLinearMap := by
    apply LinearMap.ext
    intro z
    change ContinuousLinearMap.adjoint Y.l.toContinuousLinearMap
      ((T (b (η s)) (0,Y.j 0 + Y.l z)).2 - Y.j (T (b (η s)) (0,Y.j 0 + Y.l z)).1) = _
    rw [M.right,map_zero,zero_add,sub_zero]; rfl
  rw [h]

theorem small_product {d : ℝ} {δ : J → ℝ≥0}
    (hδ : ∀ t ∈ P, (δ t : ℝ) = |LinearMap.det (planeEnd Y T t)| ^ d)
    {f v : J → ℂ} (hp : ∀ t ∈ P, f t * v t = (δ t : ℂ))
    (s : S) : f (b (η s)) * v (b (η s)) = ↑(|(Gram.restriction Y.l (B (η s))).det| ^ d) := by
  rw [hp _ (M.small _),hδ _ (M.small _),M.small_det]

end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
