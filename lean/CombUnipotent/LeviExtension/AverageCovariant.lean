import CombUnipotent.LeviExtension.WeightedRestriction
import CombUnipotent.LeviExtension.ContinuousRestriction
import CombUnipotent.LeviExtension.MeanCovarianceTest
import CombUnipotent.LeviExtension.VectorMeanCovariance
import CombUnipotent.LeviExtension.VectorMean
import CombUnipotent.LeviExtension.LeviCovariance
import CombUnipotent.LeviExtension.CovariantModule

/-! # A regular covariant lift obtained by the real compact mean -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Average an arbitrary inverse coefficient lift. The integral at one
is constant. Compact covariance then extends to the entire subgroup. -/
theorem average_covariant (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U)
    {u : U} {b : G → U} (hb : b ∈ regular (CoverRing.ring s) U)
    (he : ∀ h : H, b h.val = ρ h⁻¹ u) :
    ∃ x ∈ covariantModule hE hl (fun h ↦ ρ h⁻¹), x 1 = u := by
  obtain ⟨_, _, _, _, _, ht⟩ := hs.topology
  have : CompactSpace (realLevi s E) := isCompact_iff_compactSpace.mp
    (levi_closed hE ht).isCompact
  obtain ⟨R, hR, hr⟩ := compact_mean (inclusion hc)
  obtain ⟨M, hM⟩ := vector_mean U R
  let Y (g : G) (h : H) := ρ h (b (g * h.val))
  let x (g : G) := M (Y g)
  have hy (g : G) : Y g ∈ regular (leviRing s H) U :=
    weighted_restriction hs ρ hρ hb g
  have hx : x ∈ regular (CoverRing.ring s) U := regular_post (weighted_family hs ρ hb) M
  have law (g : G) (k : H) (hk : k.val ∈ s.realCompact) :
      x (g * k.val) = ρ k⁻¹ (x g) := by
    let k₀ : realLevi s E := ⟨⟨k.val, hk⟩, hl k.prop⟩
    exact vector_mean_covariance R M hM (hy _) (hy _) k
      (fun c h ↦ hr c (continuous_restriction ht hs hc h) k₀)
      (ρ k⁻¹) (mean_covariance_test ρ b g k)
  refine ⟨x, ⟨hx, levi_covariance hE hs hl hc ρ hρ hx law⟩, ?_⟩
  have h₁ (h : H) : Y 1 h = u := by
    change ρ h (b (1 * h.val)) = u
    rw [one_mul, he, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  change l (M (Y 1)) = _
  rw [hM _ (regular_finite_values (hy 1))]
  simp only [h₁]
  exact hR _

end BMSZ.Theory.LeviExtension.CompactBase
