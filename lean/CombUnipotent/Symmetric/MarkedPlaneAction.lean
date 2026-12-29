import CombUnipotent.Symmetric.MarkedPlaneGroup
import CombUnipotent.Symmetric.MarkedPlaneDet

/-! # A continuous action on the standard space with determinant one -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) {i j : Fin n} (h : i ≠ j)

include h

theorem plane_mul (a b c d : ℂ) :
    planeAct B i j a b * planeAct B i j c d =
      planeAct B i j (a * c - b * conj d) (a * d + b * conj c) :=
  plane_mul_of_columns B (plane_first B h) (plane_second B h)
    (fun _ hi hj ↦ plane_outside B hi hj) a b c d

theorem plane_cancel (p : UnitBlock) :
    planeAct B i j p.val.1 p.val.2 * planeAct B i j (p⁻¹).val.1 (p⁻¹).val.2 = 1 :=
  plane_cancel_of_mul B i j p.property (plane_mul B h)

theorem plane_det {a b : ℂ} (hu : unitPair a b) :
    LinearMap.det (planeAct B i j a b) = 1 := by
  have hi := plane_first B h a b
  rw [sub_eq_add_neg, ← neg_smul] at hi
  rw [det_plane_of_basis B h _ a b (-conj b) (conj a) hi (plane_second B h a b)
    (fun _ hk hl ↦ plane_outside B hk hl a b), mul_neg, sub_neg_eq_add]
  exact hu

omit h

def planeEquiv (h : i ≠ j) (p : UnitBlock) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (planeAct B i j p.val.1 p.val.2)
    (planeAct B i j (p⁻¹).val.1 (p⁻¹).val.2) (plane_cancel B h p)
    (by have he := plane_cancel B h p⁻¹; rw [inv_inv] at he; exact he)

def planeAction (h : i ≠ j) : UnitBlock →* V ≃ₗ[ℂ] V where
  toFun := planeEquiv B h
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    change planeAct B i j 1 0 = 1
    simp [planeAct]
  map_mul' p q := LinearEquiv.toLinearMap_injective
    (plane_mul B h p.val.1 p.val.2 q.val.1 q.val.2).symm

include h

theorem plane_linear (p : UnitBlock) :
    (planeAction B h p).toLinearMap = planeAct B i j p.val.1 p.val.2 := rfl

theorem plane_action_det (p : UnitBlock) :
    LinearMap.det (planeAction B h p).toLinearMap = 1 := plane_det B h p.property

theorem plane_action_continuous :
    Continuous fun p ↦ Frame.coordinates B (planeAction B h p) :=
  (plane_continuous B i j).comp continuous_subtypeVal

end BMSZ.Counting.Symmetric.Marked.Cartan
