import CombUnipotent.LeviExtension.CartanSeriesRestriction
import CombUnipotent.LeviExtension.CartanSeriesTime
import CombUnipotent.LeviExtension.CartanSeriesOrbit
import CombUnipotent.LeviExtension.CartanSeriesFinite
import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # Positive restriction of a common finite section gives the Cartan series section -/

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

/-- Positive restriction of a common finite section gives the Cartan series section. -/
theorem cartan_series_section
    (L : minimalPrimes A ≃ ι)
    (hv : GraphFamily v w s)
    (hp : ∀ p : minimalPrimes A, (π p).val = p.val.comap e.toRingHom)
    (hs : w none = s)
    (he : e s = s)
    (hP : ∀ i : α, e (w (some (Sum.inl i))) = w (some (Sum.inl i)))
    (hN : ∀ i : β, e (w (some (Sum.inr i))) = -w (some (Sum.inr i))) :
    ∃ u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] A,
      common_section (positive_branches v L π).toRingHom u.toRingHom ∧
        ((Ideal.Quotient.mk (difference_ideal e.toRingHom)).comp u.toRingHom).Finite ∧
        u (X none) = s ∧
        ∀ i : α, u (X (some i)) = w (some (Sum.inl i)) := by
  obtain ⟨g, hw, hc, hgf⟩ := hv.finite_section
  refine ⟨g.comp (positive_section α β), ?_, ?_, ?_, ?_⟩
  · intro a p
    change positive_restriction _ _ (v (g (positive_section _ _ a)) (L p.val)) = a
    have h (x i) : v (g x) i = x := hc x i
    rw [h]
    exact positive_restriction_section _ _ a
  · exact cartan_series_finite v w s e π hv hp hs he hP hN g hc hgf
  · rw [AlgHom.comp_apply, positive_section_X, hw]
    exact hs
  · exact cartan_series_orbit w g hw

end BMSZ.Theory.LeviExtension.Effective
