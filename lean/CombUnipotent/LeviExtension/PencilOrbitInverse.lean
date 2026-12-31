import CombUnipotent.LeviExtension.PencilOrbitComplement
import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Transport eigenvectors to obtain the size equality and then apply linear_iso -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (A : End ℂ V) (B : End ℂ U) (R : End ℂ W) (S : End ℂ Z)

/-- Transport eigenvectors to obtain the size equality and then apply linear_iso. -/
theorem pencil_orbit_inverse
    (e : V ≃ₗ[ℂ] U) (f : (V × W) ≃ₗ[ℂ] (U × Z))
    (he : ∀ v, B (e v) = e (A v))
    (hf : ∀ x, (B.prodMap S) (f x) = f ((A.prodMap R) x))
    (hr : ∀ w, R (R w) = w) (hs : ∀ z, S (S z) = z) :
    ∃ r : W ≃ₗ[ℂ] Z, ∀ w, S (r w) = r (R w) := by
  have h : size R = size S := pencil_orbit_complement A B R S e f he hf
  exact linear_iso hr hs h

end BMSZ.Theory.LeviExtension.Effective
