import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The split grading is cubic and annihilates the middle block in both orders -/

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
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- The split grading is cubic and annihilates the middle block in both orders. -/
theorem witt_grading_split (y : Ω ⊗[ℂ] End ℂ (middle Q E)) :
    ((1 : Ω) ⊗ₜ[ℂ] grading hE) ^ 3 = (1 : Ω) ⊗ₜ[ℂ] grading hE ∧
      ((1 : Ω) ⊗ₜ[ℂ] grading hE) * (middleLift hE).lTensor Ω y = 0 ∧
      (middleLift hE).lTensor Ω y * ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0 := by
  exact ⟨cubic_pure Ω (grading_cubic hE),
    lift_left (middleLift hE) (grading hE) (grading_mul_middle hE) y,
    lift_right (middleLift hE) (grading hE) (middle_mul_grading hE) y⟩

end BMSZ.Theory.LeviExtension.Effective
