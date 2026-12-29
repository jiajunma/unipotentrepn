import CombUnipotent.Symmetric.MarkedRays
import Mathlib.Topology.Algebra.Group.Units

/-! # Continuous multiplicative coordinates on a compact subgroup -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked

theorem compact_units : IsCompact {z : ℂˣ | ‖(z : ℂ)‖ = 1} := by
  let S : Submonoid ℂ := {
    carrier := {z | ‖z‖ = 1}
    one_mem' := norm_one
    mul_mem' := fun {a b} ha hb ↦ (norm_mul a b).trans (by rw [show ‖a‖ = 1 from ha,
      show ‖b‖ = 1 from hb, one_mul]) }
  have hs : IsCompact (S : Set ℂ) := by
    change IsCompact {z : ℂ | ‖z‖ = 1}
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  have he : {z : ℂˣ | ‖(z : ℂ)‖ = 1} = (S.units : Set ℂˣ) := by
    ext z
    rw [SetLike.mem_coe, Submonoid.mem_units_iff]
    change ‖(z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 ∧ ‖((z⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact ⟨fun h ↦ ⟨h, by rw [h, inv_one]⟩, And.left⟩
  rw [he]
  exact Submonoid.units_isCompact hs

/-- Maximizing the norm and multiplying by any group element bounds its norm by one.
The inverse gives the reverse bound. -/
theorem compact_character {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)
    (hH : IsCompact (H : Set G)) (χ : G →* ℂ) (hχ : Continuous χ)
    {g : G} (hg : g ∈ H) : ‖χ g‖ = 1 := by
  obtain ⟨t, ht, hmax⟩ := hH.exists_isMaxOn (show (H : Set G).Nonempty from ⟨1, H.one_mem⟩)
    hχ.norm.continuousOn
  have h1 : ‖χ 1‖ ≤ ‖χ t‖ := hmax H.one_mem
  rw [map_one, norm_one] at h1
  have hb (z : G) (hz : z ∈ H) : ‖χ z‖ ≤ 1 := by
    have hm : ‖χ (t * z)‖ ≤ ‖χ t‖ := hmax (H.mul_mem ht hz)
    rw [map_mul, norm_mul] at hm
    exact le_of_mul_le_mul_left (hm.trans_eq (mul_one _).symm) (zero_lt_one.trans_le h1)
  refine le_antisymm (hb g hg) ?_
  calc
    1 = ‖χ g‖ * ‖χ g⁻¹‖ := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    _ ≤ ‖χ g‖ := mul_le_of_le_one_right (norm_nonneg _) (hb _ (H.inv_mem hg))

end BMSZ.Counting.Symmetric.Marked
