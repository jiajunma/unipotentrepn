import CombUnipotent.LeviExtension.GeometricGradingEvaluation
import CombUnipotent.LeviExtension.OrbitPointExtension
import CombUnipotent.LeviExtension.PairedOrbitCharacter
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Extend the paired orbit character and test the result with every dual coordinate -/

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
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Extend the paired orbit character and test the result with every dual coordinate. -/
theorem geometric_grading_lift [IsAlgClosed Ω] (hs : ClassicalCover s) (D : Subalgebra ℂ ((G → S) × Ω)) (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ D → z = 0) (x : Ω ⊗[ℂ] End ℂ V) (h : pairedCoordinates D (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) x) : ∃ χ : CoverRing.ring s →ₐ[ℂ] Ω, geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) = x := by
  obtain ⟨χ₀, hχ₀⟩ :=
    paired_orbit_character (s := s) (a := grading hE) D h0 x h
  obtain ⟨χ, hχext⟩ :=
    orbit_point_extension (hE := hE) (s := s) hs χ₀
  have hχ : ∀ (f : G → ℂ) (hf : f ∈ orbitAlgebra s (grading hE))
      (hc : f ∈ CoverRing.ring s) (z : Ω),
      (promote G S f, z) ∈ D → χ ⟨f, hc⟩ = z := by
    intro f hf hc z hz
    rw [hχext f hf hc]
    exact (hχ₀ ⟨f, hf⟩ z).mp hz
  exact ⟨χ, geometric_grading_evaluation (s := s) hs (grading hE)
    (grading_real hE) D x h χ hχ⟩

end BMSZ.Theory.LeviExtension.CompactBase
