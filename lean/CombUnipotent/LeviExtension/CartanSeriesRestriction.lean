import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # The positive branch map retains the common-section property -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open MvPowerSeries

variable {A ι : Type} [CommRing A] [Algebra ℂ A]
    {α β : Type} [Finite α] [Finite β]
    (v : A →ₐ[ℂ] (ι → MvPowerSeries (Option (α ⊕ β)) ℂ))
    (w : Option (α ⊕ β) → A) (s : A)
    (e : A →ₐ[ℂ] A) (π : Equiv.Perm (minimalPrimes A))

/-- The positive branch map retains the common-section property. -/
theorem cartan_series_restriction (L : minimalPrimes A ≃ ι) (g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A) (hc : common_section v.toRingHom g.toRingHom) : common_section (positive_branches v L π).toRingHom ((g.comp (positive_section α β)).toRingHom) := by
  intro a p
  change positive_restriction _ _ (v (g (positive_section _ _ a)) (L p.val)) = a
  have h (x i) : v (g x) i = x := hc x i
  rw [h]
  exact positive_restriction_section _ _ a

end BMSZ.Theory.LeviExtension.Effective
