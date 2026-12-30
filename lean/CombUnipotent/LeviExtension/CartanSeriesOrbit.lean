import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # Evaluate the positive restriction on a positive coordinate generator -/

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

/-- Evaluate the positive restriction on a positive coordinate generator. -/
theorem cartan_series_orbit (g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A) (hw : ∀ i : Option (α ⊕ β), g (X i) = w i) : ∀ i : α, (g.comp (positive_section α β)) (X (some i)) = w (some (Sum.inl i)) := by
  intro i
  rw [AlgHom.comp_apply, positive_section_X, hw]
  rfl

end BMSZ.Theory.LeviExtension.Effective
