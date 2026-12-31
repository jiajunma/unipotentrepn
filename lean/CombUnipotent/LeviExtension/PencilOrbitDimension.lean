import CombUnipotent.LeviExtension.PencilOrbitInverse
import CombUnipotent.LeviExtension.PencilOrbitRight
import CombUnipotent.LeviExtension.PencilOrbitTest
import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Construct the root intertwiner from the two sizes and then cancel the product relation -/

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

/-- Construct the root intertwiner from the two sizes and then cancel the product relation. -/
theorem pencil_orbit_dimension (hD : ∀ v, D (D v) = v) (he : finrank ℂ V = finrank ℂ U)
    (f : ((V × V) × W) ≃ₗ[ℂ] ((U × U) × Z))
    (hf : ∀ a b w, f ((D b, D a), R w) = (((f ((a, b), w)).1.2, (f ((a, b), w)).1.1), S (f ((a, b), w)).2))
    (hr : ∀ w, R (R w) = w) (hs : ∀ z, S (S z) = z) :
    ∃ r : W ≃ₗ[ℂ] Z, ∀ w, S (r w) = r (R w) := by
  obtain ⟨e, he'⟩ := pencil_orbit_right (D := D) (hD := hD) (he := he)
  refine pencil_orbit_inverse
    ((LinearEquiv.prodComm ℂ V V).toLinearMap.comp (D.prodMap D))
    (LinearEquiv.prodComm ℂ U U).toLinearMap R S e f he' ?_ hr hs
  exact pencil_orbit_test (D := D) (R := R) (S := S) (f := f) (hf := hf)

end BMSZ.Theory.LeviExtension.Effective
