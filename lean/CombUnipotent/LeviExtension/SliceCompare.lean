import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceDouble
import CombUnipotent.LeviExtension.SlicePush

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

/-- Compare the two completed coordinate rings on all polynomial classes. -/
theorem slice_compare
    (he : ∀ a, e (φ a) = Ideal.Quotient.mk H (ψ a))
    (I : Ideal A)
    (h : H ≤ I.map ψ) :
    ∃ q : (B ⧸ (I.map φ)) ≃ₐ[ℂ] (P ⧸ (I.map ψ)),
      ∀ a, q (Ideal.Quotient.mk _ (φ a)) = Ideal.Quotient.mk _ (ψ a) := by
  obtain ⟨q, hq⟩ := slice_double (slice_push he I) h
  exact ⟨q, fun a => hq (φ a) (ψ a) (he a)⟩

end BMSZ.Theory.LeviExtension.Effective
