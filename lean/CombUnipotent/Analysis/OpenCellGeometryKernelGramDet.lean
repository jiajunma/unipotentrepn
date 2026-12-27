import CombUnipotent.Analysis.OpenCellGeometryKernelGramSubgroups

/-! # The determinant on the realified X₀ block -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
variable {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Parabolic ι η κ}

open ContinuousLinearMap

def restriction (l : Z →ₗᵢ[ℝ] D) : (D →L[ℝ] D) →L[ℝ] (Z →L[ℝ] Z) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T ↦ (adjoint l.toContinuousLinearMap).comp
      (T.comp l.toContinuousLinearMap)
    map_add' := by
      intro T S
      ext x
      simp
    map_smul' := by
      intro c T
      ext x
      simp }

namespace Witt
variable (Y : Witt Q A B Z)

omit [FiniteDimensional ℝ U] in
theorem restricts (s : S) (z : Z) :
    Y.l (restriction Y.l (B (η s)) z) = B (η s) (Y.l z) := by
  obtain ⟨w,hw⟩ := Y.invariant s z
  change Y.l (adjoint Y.l.toContinuousLinearMap (B (η s) (Y.l z))) = _
  rw [hw,left_inverse]

def isotropic : S →* (Z →L[ℝ] Z) where
  toFun s := restriction Y.l (B (η s))
  map_one' := by
    ext x
    apply Y.l.injective
    rw [Y.restricts,map_one,map_one]
    rfl
  map_mul' s t := by
    ext x
    apply Y.l.injective
    rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Y.restricts,
      Y.restricts,Y.restricts,map_mul,map_mul]
    rfl

omit [FiniteDimensional ℝ U] in
theorem polynomial {θ : S → ℂ} {a : ℝ}
    (h : ∀ s, ‖θ s‖ = |(restriction Y.l (B (η s))).det| ^ a) :
    Polynomial B η θ :=
  polynomial_det (M := Y.isotropic) (restriction Y.l) (fun _ ↦ rfl) a h

end Witt
end Gram
end BMSZ.Analysis.OpenCell.Induction
