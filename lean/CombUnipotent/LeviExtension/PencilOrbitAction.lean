import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.Analysis.IntegralMarkWitness
import CombUnipotent.Orbit.DoubleLevel

/-! # Iterate the linear action by induction on the power -/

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

/-- Iterate the linear action by induction on the power. -/
theorem pencil_orbit_action
    (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w))
    (m : ℕ) (a b : U) (w : W) :
    (X ^ m) (F ((a, b), w)) = F ((a, ((-1 : ℂ) ^ m) • b), (N ^ m) w) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [pow_succ' X m, Module.End.mul_apply, ih, h]
      have hN : N ((N ^ m) w) = (N ^ (m + 1)) w := by
        rw [pow_succ' N m, Module.End.mul_apply]
      have hb : -(((-1 : ℂ) ^ m) • b) = ((-1 : ℂ) ^ (m + 1)) • b := by
        calc
          -(((-1 : ℂ) ^ m) • b) = (-1 : ℂ) • (((-1 : ℂ) ^ m) • b) := by simp
          _ = (((-1 : ℂ) * (-1 : ℂ) ^ m) • b) := by rw [smul_smul]
          _ = ((-1 : ℂ) ^ (m + 1)) • b := by rw [← pow_succ']
      rw [hN, hb]

end BMSZ.Theory.LeviExtension.Effective
