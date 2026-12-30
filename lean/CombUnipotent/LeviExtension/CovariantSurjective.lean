import CombUnipotent.LeviExtension.CovariantEvaluation
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.AverageCovariant

/-! # Every coefficient vector occurs as the value of a regular covariant -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Surjectivity uses regularity of the individual orbit maps, including
when the target is an infinite union of finite-dimensional spaces. -/
theorem covariant_surjective (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U) :
    Function.Surjective (covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)) := by
  intro u
  obtain ⟨_, hb, he⟩ := regular_inverse_lift hs (hρ u)
  obtain ⟨x, hx, h₁⟩ := average_covariant hE hs hl hc ρ hρ hb he
  exact ⟨⟨x, hx⟩, h₁⟩

end BMSZ.Theory.LeviExtension.CompactBase
