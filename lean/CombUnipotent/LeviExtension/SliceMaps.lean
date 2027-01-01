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

/-- The two coefficient maps agree after expansion. -/
theorem slice_maps (he : ∀ a, e (φ a) = Ideal.Quotient.mk H (ψ a)) :
    (Ideal.Quotient.mk H).comp ψ = (e : B →+* P ⧸ H).comp φ := by
  ext a
  exact (he a).symm

end BMSZ.Theory.LeviExtension.Effective
