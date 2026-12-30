import CombUnipotent.LeviExtension.GeometricGradingLift
import CombUnipotent.LeviExtension.GeometricConjugationShape
import CombUnipotent.LeviExtension.PairedCoordinates

/-! # The grading lift and conjugation shape give the paired Witt shape -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {B : Subalgebra ℂ ((G → S) × Ω)} {c₀ : Ω} {x : Ω ⊗[ℂ] End ℂ V}

/-- The grading lift and conjugation shape give the paired Witt shape. -/
theorem paired_witt_shape [IsAlgClosed Ω] (hcover : ClassicalCover s)
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (q : Ω ⊗[ℂ] End ℂ V)
    (hq : pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) q)
    (hl : q * (x - c₀ • q) = 0)
    (hr : (x - c₀ • q) * q = 0)
    (hv : IsNilpotent (x - c₀ • q)) :
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)),
      IsNilpotent y ∧
        geometricConjugation s χ
          (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) = x := by
  obtain ⟨χ, hχ⟩ := geometric_grading_lift hE s hcover B h0 q hq
  obtain ⟨y, hy, hshape⟩ := geometric_conjugation_shape hE s χ c₀ x q hχ hl hr hv
  exact ⟨χ, y, hy, hshape⟩

end BMSZ.Theory.LeviExtension.Effective
