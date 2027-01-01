import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceUnique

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

/-- The specified series map is bijective on the signed quotient. -/
theorem slice_bijective
    (q : MvPowerSeries α ℂ ≃ₐ[ℂ] B)
    (u : MvPowerSeries α ℂ →ₐ[ℂ] B)
    (hq : ∀ i, q (MvPowerSeries.X i) = u (MvPowerSeries.X i)) :
    Function.Bijective u := by
  have h : ∀ x, u x = q x := fun x => (slice_unique q u hq x).symm
  constructor
  · intro a b hab
    apply q.injective
    rw [← h a, ← h b]
    exact hab
  · intro b
    obtain ⟨a, ha⟩ := q.surjective b
    exact ⟨a, (h a).trans ha⟩

end BMSZ.Theory.LeviExtension.Effective
