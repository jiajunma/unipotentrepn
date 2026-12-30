import CombUnipotent.LeviExtension.CartanSeriesSection
import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs

/-! # Combine the positive comparison data with the Cartan series section -/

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

/-- Combine the positive comparison data with the Cartan series section. -/
theorem cartan_series_graph [Finite ι]
    (hv : GraphFamily v w s)
    (hp : ∀ p : minimalPrimes A, (π p).val = p.val.comap e.toRingHom)
    (hs : w none = s)
    (he : e s = s)
    (hP : ∀ i : α, e (w (some (.inl i))) = w (some (.inl i)))
    (hN : ∀ i : β, e (w (some (.inr i))) = -w (some (.inr i))) :
    ∃ (L : minimalPrimes A ≃ ι) (m : ℕ)
      (u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] A),
      power_bound (positive_branches v L π).toRingHom s m ∧
      difference_ideal e.toRingHom ≤ RingHom.ker (positive_branches v L π).toRingHom ∧
      (∀ x, positive_branches v L π x = 0 →
        s ^ (m + m) * x ∈ difference_ideal e.toRingHom) ∧
      common_section (positive_branches v L π).toRingHom u.toRingHom ∧
      ((Ideal.Quotient.mk (difference_ideal e.toRingHom)).comp u.toRingHom).Finite ∧
      u (X none) = s ∧
      ∀ i : α, u (X (some i)) = w (some (Sum.inl i)) := by
  letI : Finite ι := inferInstance
  obtain ⟨L, m, hL, hb, hj, hr, hF⟩ :=
    positive_comparison (v := v) (w := w) (s := s) (e := e) (π := π)
      hv hp hs he hP hN
  obtain ⟨u, hcu, hfu, hnone, hsome⟩ :=
    cartan_series_section (v := v) (w := w) (s := s) (e := e) (π := π)
      L hv hp hs he hP hN
  refine ⟨L, m, u, ?_, ?_, ?_, hcu, hfu, hnone, hsome⟩
  · assumption
  · assumption
  · assumption

end BMSZ.Theory.LeviExtension.Effective
