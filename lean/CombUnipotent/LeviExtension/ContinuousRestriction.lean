import CombUnipotent.LeviExtension.LeviRing
import CombUnipotent.LeviExtension.MeanClosed
import CombUnipotent.LeviExtension.MeanRegular

/-! # Continuity after restriction to the compact real Levi -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- A regular scalar on an intermediate subgroup has continuous
restriction under the actual real compact inclusion. -/
theorem continuous_restriction [TopologicalSpace s.realCompact]
    (ht : CompactCoordinates s) (hs : ClassicalCover s)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    {b : H → ℂ} (hb : b ∈ leviRing s H) :
    Continuous fun k : realLevi s E ↦ b (inclusion hc k) := by
  obtain ⟨a, ha, he⟩ := regular_scalar_lift hb
  have h := (regular_left ht hs ha 1).comp (continuous_subtypeVal :
    Continuous (fun k : realLevi s E ↦ k.val))
  apply h.congr
  intro k
  change a (1 * k.val.val) = _
  rw [one_mul]
  exact he (inclusion hc k)

end BMSZ.Theory.LeviExtension.CompactBase
