import CombUnipotent.LeviExtension.PencilOrbitTrace
import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Eigenspace transport and cancellation give complement size equality -/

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

/-- Eigenspace transport and cancellation give complement size equality. -/
theorem pencil_orbit_complement (e : V ≃ₗ[ℂ] U) (f : (V × W) ≃ₗ[ℂ] (U × Z)) (he : ∀ v, B (e v) = e (A v)) (hf : ∀ x, (B.prodMap S) (f x) = f ((A.prodMap R) x)) : size R = size S := by
  have hAB : size A = size B :=
    pencil_orbit_trace (A := A) (B := B) e he
  have hprod : size (A.prodMap R) = size (B.prodMap S) :=
    pencil_orbit_trace (A := A.prodMap R) (B := B.prodMap S) f hf
  rw [size_prod A R, size_prod B S, hAB] at hprod
  exact add_left_cancel hprod

end BMSZ.Theory.LeviExtension.Effective
