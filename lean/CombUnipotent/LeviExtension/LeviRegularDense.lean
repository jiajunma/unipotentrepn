import CombUnipotent.LeviExtension.WeightedVanish
import CombUnipotent.LeviExtension.LeviTranslateExpansion

/-! # Real compact points detect every regular scalar on the Levi cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

include hE in
/-- Detection on the compact real Levi, including all components of
the complex Levi and all sheets of the cover. -/
theorem levi_regular_dense (hs : ClassicalCover s)
    {x : G → ℂ} (hx : x ∈ CoverRing.ring s)
    (h₀ : ∀ h : (levi s E ⊓ s.realCompact : Subgroup G), x h.val = 0)
    (z : G) (hz : z ∈ levi s E) : x z = 0 := by
  let L := levi s E ⊓ s.realCompact
  obtain ⟨R, hR, ha⟩ := levi_mean hE hs (H := L) le_rfl
  obtain ⟨n, t, b, hb, he⟩ := levi_translate_expansion hs L z hx
  let y (i : Fin n) (h : L) := b i h * x (z * (t i).val⁻¹ * h.val)
  have hy (i : Fin n) : R (y i) = 0 := by
    have ht : (t i).val ∈ levi s E := (t i).prop.1
    exact weighted_vanish hE hs hx h₀ R ha
      ((levi s E).mul_mem hz ((levi s E).inv_mem ht)) (hb i)
  have h : (fun _ : L ↦ x z) = ∑ i, y i := by
    funext u
    rw [Finset.sum_apply]
    exact he u
  rw [← hR (x z), h, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hy i

end BMSZ.Theory.LeviExtension.CompactBase
