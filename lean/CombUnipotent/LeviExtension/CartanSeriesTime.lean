import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # Evaluation at none reduces directly to hs -/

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

/-- Evaluation at none reduces directly to hs. -/
theorem cartan_series_time (hs : w none = s) (g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A) (hw : ∀ i : Option (α ⊕ β), g (X i) = w i) : (g.comp (positive_section α β)) (X (none : Option α)) = s := by
  rw [AlgHom.comp_apply, positive_section_X, hw]
  exact hs

end BMSZ.Theory.LeviExtension.Effective
