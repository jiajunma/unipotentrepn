import CombUnipotent.Theory.GoodIntegralPlane

/-! # The off-diagonal block and the compact skew-adjoint lift -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical InnerProductSpace

namespace Directional.Plane

variable {D I : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {b : I → D →ₗ[ℝ] D}
  (M : Hyperbolic.Space b) (L : Submodule ℝ D)

def block (X : D →ₗ[ℝ] D) : D →ₗ[ℝ] D :=
  Lᗮ.starProjection.toLinearMap.comp (X.comp L.starProjection.toLinearMap)

def Infinitesimal (X : D →ₗ[ℝ] D) : Prop :=
  (∀ x y, M.form (X x) y + M.form x (X y) = 0) ∧
  ∀ i x, X (b i x) = b i (X x)

namespace Compatible

variable {M L} (h : Compatible M L) {X : D →ₗ[ℝ] D} (hX : Infinitesimal M X)

include h hX in
theorem block_mem : Infinitesimal M (block L X) := by
  constructor
  · intro x y
    change ⟪M.R y,Lᗮ.starProjection (X (L.starProjection x))⟫_ℝ +
      ⟪M.R (Lᗮ.starProjection (X (L.starProjection y))),x⟫_ℝ = 0
    rw [← Submodule.inner_starProjection_left_eq_right,h.project,← h.project',
      Submodule.inner_starProjection_left_eq_right]
    exact hX.1 _ _
  · intro i x
    change Lᗮ.starProjection (X (L.starProjection (b i x))) =
      b i (Lᗮ.starProjection (X (L.starProjection x)))
    rw [h.commute,hX.2,h.commute']

include h hX in
theorem adjoint_mem : Infinitesimal M (LinearMap.adjoint X) := by
  constructor
  · intro x y
    obtain ⟨v,rfl⟩ := M.R.surjective x
    have hx := hX.1 (M.R y) v
    unfold Hyperbolic.Space.form at *
    rw [LinearMap.adjoint_inner_right,h.isometry,LinearMap.adjoint_inner_left]
    rw [real_inner_comm (M.R v),real_inner_comm (X v)]
    rwa [h.isometry] at hx
  · intro i x
    obtain ⟨j,hj⟩ := M.transpose i
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right,hj,hj,LinearMap.adjoint_inner_right,hX.2]

include h hX in
theorem split :
    ∃ Y : D →ₗ[ℝ] D, Infinitesimal M Y ∧ (∀ x y, ⟪Y x,y⟫_ℝ + ⟪x,Y y⟫_ℝ = 0) ∧
      ∀ x ∈ L, X x - Y x ∈ L := by
  let A := block L X
  let B := LinearMap.adjoint A
  have hA : Infinitesimal M A := h.block_mem hX
  have hB : Infinitesimal M B := h.adjoint_mem hA
  refine ⟨A - B,⟨?_,?_⟩,?_,?_⟩
  · intro x y
    have a := hA.1 x y
    have b := hB.1 x y
    unfold Hyperbolic.Space.form at *
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,inner_sub_left,inner_sub_right]
    linear_combination a - b
  · intro i x
    rw [LinearMap.sub_apply,LinearMap.sub_apply,hA.2,hB.2,map_sub]
  · intro x y
    rw [LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_right,inner_sub_left]
    unfold B
    rw [LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_left]
    ring
  · intro x hx
    have hzero : B x = 0 := by
      apply ext_inner_right ℝ
      intro y
      rw [inner_zero_left]
      exact (LinearMap.adjoint_inner_left A y x).trans
        ((L.mem_orthogonal _).mp (Lᗮ.starProjection_apply_mem _) x hx)
    rw [LinearMap.sub_apply,hzero,sub_zero]
    change X x - Lᗮ.starProjection (X (L.starProjection x)) ∈ L
    rw [Submodule.starProjection_eq_self_iff.mpr hx,Submodule.starProjection_orthogonal_val,
      sub_sub_cancel]
    exact L.starProjection_apply_mem _

end Compatible
end Directional.Plane

end BMSZ.Theory.GoodIntegral
