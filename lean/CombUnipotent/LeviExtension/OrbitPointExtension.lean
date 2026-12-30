import CombUnipotent.LeviExtension.OrbitBaseInclusion
import CombUnipotent.LeviExtension.OrbitAverageRetraction
import CombUnipotent.LeviExtension.SplitAlgebraLift
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Extend the orbit-algebra character using an explicitly constructed averaging retraction -/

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

/-- Extend the orbit-algebra character using an explicitly constructed averaging retraction. -/
theorem orbit_point_extension [IsAlgClosed Ω] (hs : ClassicalCover s)
    (χ : orbitAlgebra s (grading hE) →ₐ[ℂ] Ω) :
    ∃ ψ : CoverRing.ring s →ₐ[ℂ] Ω,
      ∀ (f : G → ℂ) (ha : f ∈ orbitAlgebra s (grading hE))
        (hb : f ∈ CoverRing.ring s), ψ ⟨f, hb⟩ = χ ⟨f, ha⟩ := by
  classical
  have hAB : orbitAlgebra s (grading hE) ≤ CoverRing.ring s :=
    orbit_base_inclusion hE s
  obtain ⟨r, hr, hm⟩ :=
    orbit_average_retraction (s := s) (hE := hE) hs hAB
  letI : Algebra.FiniteType ℂ (CoverRing.ring s) := CoverRing.finite s
  obtain ⟨e, he⟩ :=
    split_algebra_lift (Subalgebra.inclusion hAB) χ r hr hm
  refine ⟨e, ?_⟩
  intro f ha hb
  have h₁ := he (⟨f, ha⟩ : orbitAlgebra s (grading hE))
  have h₂ :
      Subalgebra.inclusion hAB (⟨f, ha⟩ : orbitAlgebra s (grading hE)) =
        (⟨f, hb⟩ : CoverRing.ring s) := by
    apply Subtype.ext
    rfl
  rw [h₂] at h₁
  exact h₁

end BMSZ.Theory.LeviExtension.CompactBase
