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

/-- Imposing nested ideals in either order gives the same signed quotient. -/
theorem slice_double
    (he : K.map (Ideal.Quotient.mk H) = J.map (e : B →+* P ⧸ H))
    (h : H ≤ K) :
    ∃ q : (B ⧸ J) ≃ₐ[ℂ] (P ⧸ K),
      ∀ (x : B) (y : P), e x = Ideal.Quotient.mk H y → q (Ideal.Quotient.mk J x) = Ideal.Quotient.mk K y := by
  refine ⟨(Ideal.quotientEquivAlg J (K.map (Ideal.Quotient.mk H)) e he).trans
    (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ h), ?_⟩
  intro x y hxy
  rw [AlgEquiv.trans_apply]
  change (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ h)
    (Ideal.Quotient.mk (K.map (Ideal.Quotient.mk H)) (e x)) = Ideal.Quotient.mk K y
  rw [hxy]
  rfl

end BMSZ.Theory.LeviExtension.Effective
