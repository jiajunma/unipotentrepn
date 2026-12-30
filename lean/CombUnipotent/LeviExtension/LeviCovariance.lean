import CombUnipotent.LeviExtension.LeviRegularDense
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.LeftTranslateRegular
import CombUnipotent.LeviExtension.RegularCoordinate

/-! # Right covariance on the full Levi from the compact equations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

include hE in
/-- A regular coefficient identity on the real compact Levi extends
to any intermediate subgroup on which the action is regular. -/
theorem levi_covariance (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U)
    {x : G → U} (hx : x ∈ regular (CoverRing.ring s) U)
    (h₀ : ∀ g (h : H), h.val ∈ s.realCompact → x (g * h.val) = ρ h⁻¹ (x g))
    (g : G) (h : H) : x (g * h.val) = ρ h⁻¹ (x g) := by
  obtain ⟨b, hb, he⟩ := regular_inverse_lift hs (hρ (x g))
  rw [← he h, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  let y : G → U := (fun k ↦ x (g*k)) - b
  have hy : y ∈ regular (CoverRing.ring s) U :=
    Submodule.sub_mem _ (left_translate_regular hs g hx) hb
  refine levi_regular_dense hE hs (regular_coordinate hy l) ?_ h.val (hl h.prop)
  intro k
  let u : H := ⟨k.val, hc k.prop⟩
  change l (x (g * u.val) - b u.val) = 0
  rw [he, h₀ g u k.prop.2, sub_self, map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
