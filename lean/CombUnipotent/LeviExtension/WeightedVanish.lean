import CombUnipotent.LeviExtension.LeviRing
import CombUnipotent.LeviExtension.MeanLevi

/-! # Detecting a Levi coefficient by a weighted translate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- If a scalar coefficient vanishes on the real compact Levi then
each of its translates by the full Levi has zero mean against every
regular test function on the subgroup. -/
theorem weighted_vanish (hs : ClassicalCover s)
    {x : G → ℂ} (hx : x ∈ CoverRing.ring s) (h₀ : ∀ h : H, x h.val = 0)
    (R : Dual ℂ (H → ℂ))
    (ha : ∀ y ∈ CoverRing.ring s, averaged R y ∈ orbitAlgebra s (grading hE))
    {z : G} (hz : z ∈ levi s E) {b : H → ℂ} (hb : b ∈ leviRing s H) :
    R (fun h : H ↦ b h * x (z * h.val)) = 0 := by
  obtain ⟨a, hA, he⟩ := regular_scalar_lift hb
  let y : G → ℂ := fun g ↦ a (z⁻¹ * g) * x g
  have hy : y ∈ CoverRing.ring s :=
    (CoverRing.ring s).mul_mem (regular_translate hs _ hA) hx
  have h := orbit_invariant _ _ (ha y hy) 1 z ((fixes_iff_levi hE s z).mpr hz)
  rw [one_mul] at h
  have hw : (fun k : H ↦ b k * x (z * k.val)) = (fun k : H ↦ y (z * k.val)) := by
    funext k
    rw [show y (z * k.val) = a (z⁻¹ * (z * k.val)) * x (z * k.val) from rfl,
      inv_mul_cancel_left, he]
  have he₀ : (fun k : H ↦ y (1 * k.val)) = 0 := by
    funext k
    rw [one_mul]
    change a _ * x k.val = 0
    rw [h₀, mul_zero]
  rw [hw]
  exact h.trans (show R (fun k : H ↦ y (1 * k.val)) = 0 by rw [he₀, map_zero])

end BMSZ.Theory.LeviExtension.CompactBase
