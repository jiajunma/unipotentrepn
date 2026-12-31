import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # The polynomial lift property is closed under multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.AC BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Classical

variable {V Ω σ : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [CommRing Ω] [Algebra ℂ Ω] {xs : DualPart}
    {φ : Poly V →ₐ[ℂ] Ω} {z : Ω} {p : Polynomial (Poly V)}
    {α : MvPolynomial σ ℂ →ₐ[ℂ] Ω}
    {β : ↥Q.p → ℂ → MvPolynomial σ ℂ →ₐ[ℂ] ℂ}
    {f g : MvPolynomial σ ℂ}

/-- The polynomial lift property is closed under multiplication. -/
theorem punctured_polynomial_mul {V Ω σ : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V} [CommRing Ω] [Algebra ℂ Ω] {φ : Poly V →ₐ[ℂ] Ω} {z : Ω} {α : MvPolynomial σ ℂ →ₐ[ℂ] Ω} {β : ↥Q.p → ℂ → MvPolynomial σ ℂ →ₐ[ℂ] ℂ} {f g : MvPolynomial σ ℂ} (hf : polynomialLift Q φ z α β f) (hg : polynomialLift Q φ z α β g) : polynomialLift Q φ z α β (f * g) := by
  unfold polynomialLift at hf hg ⊢
  rcases hf with ⟨P, hαf, hβf⟩
  rcases hg with ⟨S, hαg, hβg⟩
  refine ⟨P * S, ?_, ?_⟩
  · rw [map_mul, hαf, hαg, Polynomial.eval₂_mul]
  · intro y a
    rw [map_mul, hβf y a, hβg y a, Polynomial.eval₂_mul]

end BMSZ.Theory.LeviExtension.Effective
