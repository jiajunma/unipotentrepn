import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # A finite common section induces a finite map after the positive section -/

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

/-- A finite common section induces a finite map after the positive section. -/
theorem cartan_series_finite
    (hv : GraphFamily v w s)
    (hp : ∀ p, (π p).val = p.val.comap e.toRingHom)
    (hs : w none = s)
    (he : e s = s)
    (hP : ∀ i, e (w (some (.inl i))) = w (some (.inl i)))
    (hN : ∀ i, e (w (some (.inr i))) = -w (some (.inr i)))
    (g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A)
    (hc : common_section v.toRingHom g.toRingHom)
    (hf : g.toRingHom.Finite) :
    ((Ideal.Quotient.mk (difference_ideal e.toRingHom)).comp
      ((g.comp (positive_section α β)).toRingHom)).Finite := by
  obtain ⟨_, _, _, _, _, _, _, hg⟩ :=
    signed_graph_action (e := e) (π := π) hv hp hs he hP hN
  have hInt := hg g hc
  apply finite_positive_section (g := g) (e := e) <;> assumption

end BMSZ.Theory.LeviExtension.Effective
