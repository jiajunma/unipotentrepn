import CombUnipotent.Orbit.OperatorRoot
import CombUnipotent.Orbit.Rebase

/-! # A compatible classical space for a prescribed regular form

Compare a complex bilinear form with a classical one of the same
symmetry on the same space. There is no auxiliary real structure
on the new form yet. Following the comparison in Orbit.AdjustForm,
take the polynomial square root of their ratio and transport all
the auxiliary data at once.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open BMSZ.Orbit LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {B : LinearMap.BilinForm ℂ V}

def formRatio (C : ClassicalSpace V) (B : LinearMap.BilinForm ℂ V) : Module.End ℂ V :=
  (C.B.toDual C.nondegenerate).symm.toLinearMap.comp B

theorem formRatio_apply (C : ClassicalSpace V) (B : LinearMap.BilinForm ℂ V) (x y : V) :
    C.B (formRatio C B x) y = B x y :=
  congrArg (fun g : Module.Dual ℂ V ↦ g y) ((C.B.toDual C.nondegenerate).apply_symm_apply (B x))

theorem formRatio_injective (C : ClassicalSpace V) (hb : B.Nondegenerate) :
    Function.Injective (formRatio C B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply hb.1
  intro y
  rw [← formRatio_apply C, hx, map_zero, LinearMap.zero_apply]

theorem formRatio_adjoint (hs : ∀ x y, B y x = C.ε * B x y) (x y : V) :
    C.B (formRatio C B x) y = C.B x (formRatio C B y) := by
  rw [formRatio_apply, C.B_swap (formRatio C B y) x, formRatio_apply, ← hs]

theorem form_isometry (hb : B.Nondegenerate) (hs : ∀ x y, B y x = C.ε * B x y) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x y, C.B (e x) (e y) = B x y := by
  have hi := formRatio_injective C hb
  obtain ⟨q, hq⟩ := SquareRoot.invertible hi
  let A := Polynomial.aeval (formRatio C B) q
  have hr : A * A = formRatio C B := hq
  have ha : Function.Injective A := by
    intro x y he
    apply hi
    rw [← hr, Module.End.mul_eq_comp, comp_apply, comp_apply, he]
  refine ⟨LinearEquiv.ofInjectiveEndo A ha, fun x y ↦ ?_⟩
  change C.B (A x) (A y) = _
  rw [← SquareRoot.eval_adjoint (formRatio_adjoint hs) q (A x) y]
  change C.B ((A * A) x) y = _
  rw [hr, formRatio_apply]

theorem realize_form (C : ClassicalSpace V) (hb : B.Nondegenerate)
    (hs : ∀ x y, B y x = C.ε * B x y) :
    ∃ C' : ClassicalSpace V, C'.B = B ∧ C'.ε = C.ε := by
  obtain ⟨e, he⟩ := form_isometry hb hs
  exact ⟨C.rebase e, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he x y, rfl⟩

end BMSZ.Counting.DualGroup
