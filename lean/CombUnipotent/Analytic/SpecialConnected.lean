import CombUnipotent.Analytic.SpecialRowUnit

/-! # Path connectedness and the determinant coordinates -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix.SpecialLinearGroup

theorem special_connected {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]  :
    PathConnectedSpace (Matrix.SpecialLinearGroup ι ℂ) := by
  classical
  let i : ι := Classical.arbitrary ι
  letI : PathConnectedSpace (Matrix.GeneralLinearGroup ι ℂ) :=
    unit_group_path_connected (R := Matrix ι ι ℂ)
  exact (special_retract_surj i).pathConnectedSpace (special_retract_continuous i)

theorem special_hausdorff {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    T2Space (Matrix.SpecialLinearGroup ι ℂ) := by
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space

theorem det_unit_step_det {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (u : ℂˣ) :
    Matrix.GeneralLinearGroup.det (detUnitStep i u) = u := by
  apply Units.ext
  exact det_step_value i u.val

theorem det_unit_step_product {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (u v : ℂˣ) :
    detUnitStep i (u * v) = detUnitStep i u * detUnitStep i v := by
  apply Units.ext
  exact det_step_mul i u.val v.val

theorem det_unit_step_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (detUnitStep i) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact (det_step_continuous i).comp (Units.continuous_val : Continuous (fun z : ℂˣ => z.val))
  · exact (det_step_continuous i).comp (Units.continuous_coe_inv : Continuous (fun z : ℂˣ => z.inv))

theorem det_recover_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (detRecover i) := by
  have hf : Continuous (detUnitStep i) := by
    rw [Units.continuous_iff]
    constructor
    · exact (det_step_continuous i).comp Units.continuous_val
    · exact (det_step_continuous i).comp Units.continuous_coe_inv
  exact (hf.comp continuous_snd).mul
    (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_fst)

theorem det_recover_left {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Function.LeftInverse (detRecover i) (detCoordinates i) := by
  intro g
  apply Units.ext
  change detStep i (Matrix.GeneralLinearGroup.det g).val * specialRow i g = g.val
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact special_row_recover i g

theorem det_recover_right {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Function.RightInverse (detRecover i) (detCoordinates i) := by
  intro q
  have h : Matrix.GeneralLinearGroup.det (detRecover i q) = q.2 := by
    unfold detRecover
    rw [map_mul, coeToGL_det, mul_one]
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact det_step_value i q.2.val
  change (specialRetract i (detRecover i q), Matrix.GeneralLinearGroup.det (detRecover i q)) = q
  apply Prod.ext
  · apply (special_retract_fiber i (detRecover i q) q.1).mpr
    have h' := congrArg (fun u : ℂˣ => u.val) h
    rw [Matrix.GeneralLinearGroup.val_det_apply] at h'
    rw [h']
    rfl
  · exact h

theorem det_coordinates_right_action {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) (s : Matrix.SpecialLinearGroup ι ℂ) :
    detCoordinates i (g * toGL s) = ((detCoordinates i g).1 * s, (detCoordinates i g).2) := by
  apply Prod.ext
  · exact special_row_equivariant i g s
  · change Matrix.GeneralLinearGroup.det (g * toGL s) = Matrix.GeneralLinearGroup.det g
    rw [map_mul, coeToGL_det, mul_one]

theorem special_coordinates_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (detCoordinates i) := by
  exact (special_retract_continuous (ι := ι) i).prodMk
    (Matrix.GeneralLinearGroup.continuous_det (n := ι) (R := ℂ))

end BMSZ.Counting.Analytic
