import CombUnipotent.Symmetric.MarkedAxisUnitLemmas
import CombUnipotent.Symmetric.MarkedAxisUnitIdentities

/-! # The coordinate exponentials as units of the operator algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def operatorUnits : (V ≃ₗ[ℂ] V) ≃* (V →L[ℂ] V)ˣ where
  toFun g := g.toContinuousLinearEquiv.toUnit
  invFun g := (ContinuousLinearEquiv.unitsEquiv ℂ V g).toLinearEquiv
  left_inv := operator_unit_back
  right_inv := operator_unit_forth
  map_mul' := operator_unit_mul

theorem operatorUnits_apply (g : V ≃ₗ[ℂ] V) (v : V) :
    (operatorUnits V g).val v = g v := rfl

theorem operatorUnits_symm_apply (g : (V →L[ℂ] V)ˣ) (v : V) :
    (operatorUnits V).symm g v = g.val v := rfl

variable {V} {n : ℕ} (B : Basis (Fin n) ℂ V) (i : Fin n)

def axisUnit (z : ℂ) : (V →L[ℂ] V)ˣ :=
  operatorUnits V (diag B (coordRay i z))

theorem axisUnit_zero : axisUnit B i 0 = 1 := by
  rw [axisUnit, coordinate_diagonal_zero, map_one]

theorem axisUnit_add (s t : ℂ) : axisUnit B i (s + t) = axisUnit B i s * axisUnit B i t := by
  unfold axisUnit
  rw [coordinate_diagonal_add, map_mul]

theorem axisUnit_apply (z : ℂ) (v : V) :
    (axisUnit B i z).val v = v + (Complex.exp z - 1) • (basisAxis B i).val v := by
  have he : (diag B (coordRay i z)).toLinearMap =
      LinearMap.id + (Complex.exp z - 1) • (basisAxis B i).val :=
    B.ext fun j ↦ coordinate_diagonal_basis B i z j
  exact DFunLike.congr_fun he v

theorem axisUnit_val (z : ℂ) :
    (axisUnit B i z).val =
      1 + (Complex.exp z - 1) • LinearMap.toContinuousLinearMap (basisAxis B i).val :=
  ContinuousLinearMap.ext (axisUnit_apply B i z)

theorem axisUnit_smooth :
    letI : CompleteSpace V := FiniteDimensional.complete ℂ V
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V →L[ℂ] V) ∞ (axisUnit B i) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  apply coordinate_smooth_into_units
  simp_rw [axisUnit_val]
  exact coordinate_affine_smooth _ _

theorem axisUnit_derivative :
    HasDerivAt (fun z ↦ (axisUnit B i z).val)
      (LinearMap.toContinuousLinearMap (basisAxis B i).val) 0 := by
  simp_rw [axisUnit_val]
  exact coordinate_affine_derivative _ _

theorem axisUnit_entry (v : V) (L : Dual ℂ V) :
    HasDerivAt (fun z ↦ L ((axisUnit B i z).val v)) (L ((basisAxis B i).val v)) 0 := by
  simp_rw [axisUnit_apply]
  exact coordinate_scalar_entry _ _ _

end BMSZ.Counting.Symmetric.Marked.Cartan
