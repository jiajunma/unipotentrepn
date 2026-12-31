import CombUnipotent.Analysis.IntegralMarkOrbitFrame
import CombUnipotent.LeviExtension.PencilResidualTrace
import CombUnipotent.LeviExtension.PencilShortSeparation

/-! # The nonzero residual separates L − (−L) from every commutator with T -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (T L : End ℂ V) (p : V →ₗ[ℂ] W) (x : V)

/-- The nonzero residual separates L − (−L) from every commutator with T. -/
theorem pencil_residual_separation (T L : End ℂ V) (p : V →ₗ[ℂ] W) (x : V) (ht : T x = 0) (hp : ∀ v : V, p (T v) = 0) (hl : p (L x) ≠ 0) : ∀ Z : End ℂ V, L - (-L) ≠ ⁅Z, T⁆ := by
  intro Z h
  have hleft : p ((L - (-L)) x) = (2 : ℂ) • p (L x) := by
    calc
      p ((L - (-L)) x) = p (L x - (-L) x) := by
        rw [LinearMap.sub_apply]
      _ = p (L x) - p ((-L) x) := by
        rw [map_sub]
      _ = p (L x) - p (-(L x)) := by
        rw [LinearMap.neg_apply]
      _ = p (L x) - (-p (L x)) := by
        rw [map_neg]
      _ = p (L x) + p (L x) := by
        rw [sub_neg_eq_add]
      _ = (2 : ℂ) • p (L x) := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have htrace : p (⁅Z, T⁆ x) = 0 :=
    pencil_residual_trace T p x ht hp Z
  have h' := congrArg (fun f : End ℂ V => p (f x)) h
  rw [hleft, htrace] at h'
  apply hl
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  simpa only [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] using
    congrArg (fun y : W => ((2 : ℂ)⁻¹) • y) h'

end BMSZ.Theory.LeviExtension.Effective
