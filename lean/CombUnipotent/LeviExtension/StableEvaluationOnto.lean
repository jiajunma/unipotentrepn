import CombUnipotent.LeviExtension.CovariantSurjective

/-! # The base-changed covariant evaluation is surjective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {H : Subgroup G} {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The base-changed covariant evaluation is surjective. -/
theorem stable_evaluation_onto (hs : ClassicalCover s) (hl : H ≤ levi s E) (hc : levi s E ⊓ s.realCompact ≤ H) (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U) : Function.Surjective ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) := by
  apply LinearMap.baseChange_surjective Ω
  exact covariant_surjective hE hs hl hc ρ hρ

end BMSZ.Theory.LeviExtension.Effective
