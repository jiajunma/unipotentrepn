import CombUnipotent.Analysis.HeisenbergLinearLift

/-! # Volume preservation for a nondegenerate real bilinear form -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory

variable {l : ℕ}
open Matrix

theorem volume_form (e j : Coord l ≃L[ℝ] Coord l)
    (h : ∀ x y, dot (e x) (j (e y)) = dot x (j y)) : MeasurePreserving e := by
  let A := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  let J := LinearMap.toMatrix' j.toLinearEquiv.toLinearMap
  have ha (x) : A *ᵥ x = e x := LinearMap.toMatrix'_mulVec _ _
  have hj (x) : J *ᵥ x = j x := LinearMap.toMatrix'_mulVec _ _
  have hm : Aᵀ * (J * A) = J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    let y : Coord l := Pi.single i 1
    apply dot_ext
    intro x
    rw [dot_comm _ x,dot_comm _ x]
    change x ⬝ᵥ (Aᵀ * (J * A)) *ᵥ y = x ⬝ᵥ J *ᵥ y
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      transpose_transpose,ha,ha,hj,hj]
    exact h x y
  have hn : J.det ≠ 0 := by
    rw [show J = LinearMap.toMatrix' j.toLinearEquiv.toLinearMap from rfl,
      LinearMap.det_toMatrix',← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hd : A.det ^ 2 = 1 := by
    apply mul_left_cancel₀ hn
    have he := congrArg Matrix.det hm
    rw [det_mul,det_mul,det_transpose] at he
    rw [mul_one]
    exact (show J.det * A.det ^ 2 = A.det * (J.det * A.det) by ring).trans he
  have he : ⇑e = A.mulVecLin := funext fun x ↦ (ha x).symm
  refine ⟨e.continuous.measurable,?_⟩
  rw [he,Real.map_matrix_volume_pi_eq_smul_volume_pi (show A.det ≠ 0 by
    intro h₀; simp [h₀] at hd)]
  rcases sq_eq_one_iff.mp hd with h|h <;> simp [h]


end BMSZ.Analysis.Heisenberg
