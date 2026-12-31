import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.LeviExtension.PencilOrbitSign
import CombUnipotent.LeviExtension.PencilOrbitAction
import CombUnipotent.Analysis.IntegralMarkWitness
import CombUnipotent.Orbit.DoubleLevel

/-! # Iterate the given power action and specialize to the odd exponent -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V}
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W)

/-- Iterate the given power action and specialize to the odd exponent. -/
theorem pencil_orbit_zero (h : ∀ (a b : U) (w : W), X (F ((a,b),w)) = F ((a,-b),N w)) (n : ℕ) (hn : N^n = 0) (a : U) (b : U) (w : W) : (X^(2*n+1)) (F ((a,b),w)) = F ((a,-b),0) := by
  have hN : N ^ (2 * n + 1) = 0 :=
    pow_eq_zero_of_le (by omega) hn
  rw [pencil_orbit_action F N h (2 * n + 1) a b w, hN,
    pencil_orbit_sign n]
  simp

end BMSZ.Theory.LeviExtension.Effective
