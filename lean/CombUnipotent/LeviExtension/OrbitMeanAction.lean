import CombUnipotent.LeviExtension.MeanCovarianceTest
import CombUnipotent.LeviExtension.OrbitGradingPoint
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Averaging commutes with multiplication by orbit-algebra functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Averaging commutes with multiplication by orbit-algebra functions. -/
theorem orbit_mean_action (R : Dual ℂ (↥(levi s E) → ℂ)) (a : orbitAlgebra s (grading hE)) (f : G → ℂ) : averaged R (a.val * f) = a.val * averaged R f := by
  funext g
  have hinv (h : levi s E) : a.val (g * h.val) = a.val g :=
    orbit_invariant s (grading hE) a.property g h.val
      ((fixes_iff_levi hE s h.val).mpr h.property)
  change R (fun h : levi s E ↦ (a.val * f) (g * h.val)) =
    a.val g * R (fun h : levi s E ↦ f (g * h.val))
  have hfun : (fun h : levi s E ↦ (a.val * f) (g * h.val)) =
      a.val g • (fun h : levi s E ↦ f (g * h.val)) := by
    funext h
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hinv h]
  rw [hfun, map_smul, smul_eq_mul]

end BMSZ.Theory.LeviExtension.CompactBase
