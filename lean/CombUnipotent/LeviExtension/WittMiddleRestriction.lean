import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.WittMiddlePreserves

/-! # Levi elements restrict to middle linear equivalences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Levi elements restrict to middle linear equivalences. -/
theorem witt_middle_restriction (k : G) (hk : k ∈ levi s E) :
    ∃ r : middle Q E ≃ₗ[ℂ] middle Q E, ∀ x : middle Q E, (r x : V) = s.rep k x := by
  have he : E.map (s.rep k).toLinearMap = E := hk
  have hg : s.rep k ∈ Q.complexK := s.compact k
  have hm : (middle Q E).map (s.rep k).toLinearMap = middle Q E :=
    witt_middle_preserves (s.rep k) hg he
  refine ⟨(s.rep k).ofSubmodules (middle Q E) (middle Q E) hm, ?_⟩
  intro x
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
