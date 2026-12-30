import CombUnipotent.LeviExtension.MeanCovarianceTest
import CombUnipotent.LeviExtension.OrbitGradingPoint
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # The mean of the translated constant one is one -/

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

/-- The mean of the translated constant one is one. -/
theorem orbit_mean_constant (R : Dual ℂ (↥(levi s E) → ℂ)) (hR : ∀ c : ℂ, R (fun _ ↦ c) = c) (r : CoverRing.ring s →ₗ[ℂ] orbitAlgebra s (grading hE)) (hr : ∀ f : CoverRing.ring s, (r f).val = averaged R f.val) : r 1 = 1 := by
  apply Subtype.ext
  rw [hr 1]
  funext g
  change R (fun h : ↥(levi s E) ↦ ((1 : CoverRing.ring s).val) (g * h.val)) =
    (1 : orbitAlgebra s (grading hE)).val g
  have hconst : (fun h : ↥(levi s E) ↦ ((1 : CoverRing.ring s).val) (g * h.val)) =
      (fun _ : ↥(levi s E) ↦ (1 : ℂ)) := by
    funext h
    simp
  rw [hconst, hR 1]
  simp

end BMSZ.Theory.LeviExtension.CompactBase
