import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # The goal follows from the symmetry of hf after decomposing x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (D : End ℂ V) (R : End ℂ W) (S : End ℂ Z)

/-- The goal follows from the symmetry of hf after decomposing x. -/
theorem pencil_orbit_test (f : ((V × V) × W) ≃ₗ[ℂ] ((U × U) × Z))
    (hf : ∀ a b w, f ((D b, D a), R w) = (((f ((a, b), w)).1.2, (f ((a, b), w)).1.1), S (f ((a, b), w)).2)) :
    ∀ x, ((LinearEquiv.prodComm ℂ U U).toLinearMap.prodMap S) (f x) = f ((((LinearEquiv.prodComm ℂ V V).toLinearMap.comp (D.prodMap D)).prodMap R) x) := by
  intro x
  rcases x with ⟨⟨a, b⟩, w⟩
  exact (hf a b w).symm

end BMSZ.Theory.LeviExtension.Effective
