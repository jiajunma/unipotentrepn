import CombUnipotent.Orbit.Eigenflag.SignedGraphAction
import CombUnipotent.Orbit.Eigenflag.FixedProductAway

/-! # Coordinates on the stable formal branches of the fixed locus -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A ι : Type*} [CommRing A] [Algebra ℂ A]
  {α β : Type} [Finite α] [Finite β]
  {v : A →ₐ[ℂ] (ι → MvPowerSeries (Option (α ⊕ β)) ℂ)}
  {w : Option (α ⊕ β) → A} {s : A}
  {π : Equiv.Perm (minimalPrimes A)}

/-- Evaluate each individually fixed prime in the family, then set
the negative coordinates to zero. -/
def positive_branches (v : A →ₐ[ℂ] (ι → MvPowerSeries (Option (α ⊕ β)) ℂ))
    (L : minimalPrimes A ≃ ι) (π : Equiv.Perm (minimalPrimes A)) :
    A →ₐ[ℂ] ({p // π p = p} → MvPowerSeries (Option α) ℂ) :=
  AlgHom.pi fun p ↦ (positive_restriction α β).comp ((Pi.evalAlgHom ℂ _ (L p.val)).comp v)

theorem positive_branches_apply (L : minimalPrimes A ≃ ι) (a : A) (p : {p // π p = p}) :
    positive_branches v L π a p = positive_restriction α β (v a (L p.val)) := rfl

/-- Scalar and positive coordinates survive unchanged even at the
integral level, and there is a common section of all the projections. -/
theorem positive_branch_coordinates (hv : GraphFamily v w s) (hs : w none = s)
    (L : minimalPrimes A ≃ ι) (π : Equiv.Perm (minimalPrimes A)) :
    (∀ p, positive_branches v L π s p = X none) ∧
    (∀ i p, positive_branches v L π (w (some (.inl i))) p = X (some i)) ∧
    (∀ i p, positive_branches v L π (w (some (.inr i))) p = 0) ∧
    ∃ g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] A,
      common_section (positive_branches v L π).toRingHom g.toRingHom ∧
      g (X none) = s ∧ ∀ i, g (X (some i)) = w (some (.inl i)) := by
  refine ⟨fun p ↦ ?_,fun i p ↦ ?_,fun i p ↦ ?_,?_⟩
  · rw [positive_branches_apply,← hs,hv.coordinates,positive_restriction_X]
  · rw [positive_branches_apply,hv.coordinates,positive_restriction_X]
  · rw [positive_branches_apply,hv.coordinates,positive_restriction_X]
  · obtain ⟨g,hg,hc,_⟩ := hv.finite_section
    refine ⟨g.comp (positive_section α β),?_,?_,fun i ↦ ?_⟩
    · intro a p
      change positive_restriction α β (v (g (positive_section α β a)) (L p.val)) = a
      have h (x i) : v (g x) i = x := hc x i
      rw [h]
      exact positive_restriction_section α β a
    · rw [AlgHom.comp_apply,positive_section_X,hg]
      exact hs
    · rw [AlgHom.comp_apply,positive_section_X,hg]
      rfl

/-- Common scalar-zero values are retained after setting all negative
variables to zero. -/
theorem positive_branch_residue (L : minimalPrimes A ≃ ι)
    (hc : ∀ a i j, X none ∣ v a i - v a j) (a : A) (i j : {p // π p = p}) :
    X none ∣ positive_branches v L π a i - positive_branches v L π a j := by
  have h := map_dvd (positive_restriction α β) (hc a (L i.val) (L j.val))
  rw [positive_restriction_X,map_sub] at h
  exact h

end BMSZ.Orbit.Eigenflag
