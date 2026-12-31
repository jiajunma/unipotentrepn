import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The column action transfers through F -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W X : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (g : U ≃ₗ[ℂ] V) (D : End ℂ V) (f : ((V × V) × W) ≃ₗ[ℂ] X)

/-- The column action transfers through F. -/
theorem pencil_column_action
    (F : ((U × U) × W) ≃ₗ[ℂ] X)
    (he : ∀ (a b : U) (w : W), F ((a, b), w) = f ((g a, D (g b)), w))
    (T : End ℂ X) (N : End ℂ W) (z : ℂ)
    (hx : ∀ (a b : V) (w : W), T (f ((a, b), w)) = f ((z • a, (-z) • b), N w)) :
    ∀ (a b : U) (w : W), T (F ((a, b), w)) = F ((z • a, (-z) • b), N w) := by
  intro a b w
  rw [he a b w, hx]
  rw [he (z • a) ((-z) • b) (N w)]
  simp

end BMSZ.Theory.LeviExtension.Effective
