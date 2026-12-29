import CombUnipotent.CountingProof.DualFormRoot

/-! # Correcting a diagonal basis without moving the given operator

If an operator is skew for two forms of the same symmetry,
a polynomial square root of their ratio commutes with it.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module
open scoped Classical
open BMSZ.Orbit LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {B : LinearMap.BilinForm ℂ V}

/-- An operator skew-adjoint for both forms commutes with their ratio. -/
theorem formRatio_commute {H : Module.End ℂ V}
    (hc : ∀ x y, C.B (H x) y = - C.B x (H y))
    (ht : ∀ x y, B (H x) y = - B x (H y)) (x : V) :
    H (formRatio C B x) = formRatio C B (H x) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  rw [map_sub, LinearMap.sub_apply, hc, formRatio_apply, formRatio_apply, ht, sub_self]

/-- A polynomial square root of the form ratio preserves the neutral operator. -/
theorem form_isometry_commuting
    (hb : B.Nondegenerate) (hs : ∀ x y, B y x = C.ε * B x y)
    {H : Module.End ℂ V} (hc : ∀ x y, C.B (H x) y = - C.B x (H y))
    (ht : ∀ x y, B (H x) y = - B x (H y)) :
    ∃ e : V ≃ₗ[ℂ] V, (∀ x y, C.B (e x) (e y) = B x y) ∧ ∀ x, H (e x) = e (H x) := by
  have hi := formRatio_injective C hb
  obtain ⟨q, hq⟩ := SquareRoot.invertible hi
  let A := Polynomial.aeval (formRatio C B) q
  have hr : A * A = formRatio C B := hq
  have ha : Function.Injective A := by
    intro x y he
    apply hi
    rw [← hr, Module.End.mul_eq_comp, comp_apply, comp_apply, he]
  refine ⟨LinearEquiv.ofInjectiveEndo A ha, ?_, ?_⟩
  · intro x y
    change C.B (A x) (A y) = _
    rw [← SquareRoot.eval_adjoint (formRatio_adjoint hs) q (A x) y]
    change C.B ((A * A) x) y = _
    rw [hr, formRatio_apply]
  · intro x
    change H (A x) = A (H x)
    exact SquareRoot.eval_commute (formRatio_commute hc ht) q x

end BMSZ.Counting.DualGroup
