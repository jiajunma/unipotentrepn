import CombUnipotent.Symmetric.MarkedDualExtension
import CombUnipotent.Symmetric.MarkedMotionForm
import CombUnipotent.Symmetric.MarkedOrderWeight

/-! # Identifying real infinitesimal functionals with complex diagonal weights -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (x : Marked n) (u : Bool)

theorem motionForm_fixed (z : Fin n → ℂ) :
    z ∈ (motionForm x u).fixed ↔ z ∈ x.motions u :=
  motion_fixed_iff x u z

def toMotion : (motionForm x u).fixed →ₗ[ℝ] x.motions u where
  toFun v := ⟨v.val, (motionForm_fixed x u v.val).mp v.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {x u} {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)
  (D : x.motions u →ₗ[ℝ] ℂ)

def diagonalRate : Dual ℂ (diagonalLie B) :=
  (extendRealDual (motionForm x u).isForm (D.comp (toMotion x u))).comp
    (diagonalEquiv B).toLinearMap

theorem diagonalRate_apply (v : x.motions u) :
    diagonalRate B D ((diagonalEquiv B).symm v.val) = D v := by
  let w : (motionForm x u).fixed := ⟨v.val, (motionForm_fixed x u v.val).mpr v.property⟩
  rw [diagonalRate, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact extendRealDual_apply (motionForm x u).isForm (D.comp (toMotion x u)) w

theorem diagonalRate_ext {f g : Dual ℂ (diagonalLie B)}
    (h : ∀ v : x.motions u,
      f ((diagonalEquiv B).symm v.val) = g ((diagonalEquiv B).symm v.val)) : f = g := by
  let e := (diagonalEquiv B).symm
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap :=
    realForm_dual_ext (motionForm x u).isForm fun v ↦ h (toMotion x u v)
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  exact DFunLike.congr_fun he w

theorem exists_diagonalRate :
    ∃! f : Dual ℂ (diagonalLie B), ∀ v : x.motions u,
      f ((diagonalEquiv B).symm v.val) = D v :=
  ⟨diagonalRate B D, diagonalRate_apply B D, fun _ h ↦
    diagonalRate_ext B fun v ↦ (h v).trans (diagonalRate_apply B D v).symm⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
