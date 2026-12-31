import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Construct the pairing equivalence by composing product and transposed equivalences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W X : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (g : U ≃ₗ[ℂ] V) (D : End ℂ V) (f : ((V × V) × W) ≃ₗ[ℂ] X)

/-- Construct the pairing equivalence by composing product and transposed equivalences. -/
theorem pencil_column_pair (hd : ∀ a : V, D (D a) = a) :
    ∃ F : ((U × U) × W) ≃ₗ[ℂ] X,
      ∀ (a b : U) (w : W), F ((a, b), w) = f ((g a, D (g b)), w) := by
  let d : V ≃ₗ[ℂ] V :=
    { toLinearMap := D
      invFun := D
      left_inv := fun x => hd x
      right_inv := fun x => hd x }
  refine ⟨(LinearEquiv.prodCongr (LinearEquiv.prodCongr g (g.trans d))
    (LinearEquiv.refl ℂ W)).trans f, ?_⟩
  intro a b w
  rfl

end BMSZ.Theory.LeviExtension.Effective
