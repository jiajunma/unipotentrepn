import CombUnipotent.Orbit.Eigenflag.FixedSeries

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped Classical
variable {A B P R : Type} [CommRing A] [CommRing B] [CommRing P] [CommRing R]
    [Algebra ℂ B] [Algebra ℂ P] [Algebra ℂ R]
    {φ : A →+* B} {ψ : A →+* P} {H K : Ideal P} {J : Ideal B}
    {e : B ≃ₐ[ℂ] (P ⧸ H)}
    {α : Type} [Finite α]

set_option maxHeartbeats 1200000

/-- An injective quotient projection forces equality of its two ideals. -/
theorem slice_faithful (h : H ≤ K)
    (hf : Function.Injective (Ideal.Quotient.factorₐ ℂ h)) :
    K = H := by
  apply le_antisymm ?_ h
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hf
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

end BMSZ.Theory.LeviExtension.Effective
