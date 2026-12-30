import CombUnipotent.Orbit.Eigenflag.SignedSeriesKernel

/-! # Restriction identifies the actual quotient on each stable graph -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable (α β : Type) [Finite α] [Finite β]

/-- The quotient is a power series ring in the scalar and the positive
variables. The comparison is restriction, also on nonpolynomial series. -/
theorem signed_series_fixed :
    ∃ e : (MvPowerSeries (Option (α ⊕ β)) ℂ ⧸
          difference_ideal (signed_series α β).toRingHom) ≃+*
          MvPowerSeries (Option α) ℂ,
      ∀ x, e (Ideal.Quotient.mk _ x) = positive_restriction α β x := by
  have ho : Function.Surjective (positive_restriction α β).toRingHom :=
    (positive_restriction_section α β).surjective
  exact ⟨(Ideal.quotEquivOfEq (signed_series_kernel α β)).trans
    (RingHom.quotientKerEquivOfSurjective ho), fun _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
