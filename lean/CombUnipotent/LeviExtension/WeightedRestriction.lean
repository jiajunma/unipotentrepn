import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.LeftTranslateRegular

/-! # Regularity of the integrand on the subgroup -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- For a regular subgroup action each integrand is a regular function
of the subgroup variable. This gives both finite span and continuous
restriction of each scalar coordinate to the compact real points. -/
theorem weighted_restriction (hs : ClassicalCover s) (ρ : H →* End ℂ U)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U)
    {b : G → U} (hb : b ∈ regular (CoverRing.ring s) U) (g : G) :
    (fun h : H ↦ ρ h (b (g * h.val))) ∈ regular (leviRing s H) U := by
  suffices ∀ y ∈ regular (leviRing s H) U,
      (fun h : H ↦ ρ h (y h)) ∈ regular (leviRing s H) U from
    this _ (regular_vector_restriction H (left_translate_regular hs g hb))
  intro y hy
  unfold regular at hy
  induction hy using Submodule.span_induction with
  | mem _ hc =>
    obtain ⟨u, rfl⟩ := hc
    exact hρ u
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact (regular (leviRing s H) U).zero_mem
  | add _ _ _ _ ha hb =>
    simp only [Pi.add_apply, map_add]
    exact (regular (leviRing s H) U).add_mem ha hb
  | smul c x _ hx =>
    change (fun h : H ↦ ρ h (c.val h • x h)) ∈ _
    simp only [map_smul]
    exact (regular (leviRing s H) U).smul_mem c hx

end BMSZ.Theory.LeviExtension.CompactBase
