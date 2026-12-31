import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # Polynomial lifts add by adding witnesses -/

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

/-- Polynomial lifts add by adding witnesses. -/
theorem punctured_polynomial_add (hf : polynomialLift Q φ z α β f)
    (hg : polynomialLift Q φ z α β g) :
    polynomialLift Q φ z α β (f + g) := by
  unfold polynomialLift at hf hg ⊢
  rcases hf with ⟨p_f, hαf, hβf⟩
  rcases hg with ⟨p_g, hαg, hβg⟩
  refine ⟨p_f + p_g, ?_, ?_⟩
  · rw [map_add, hαf, hαg, Polynomial.eval₂_add]
  · intro y a
    rw [map_add, hβf y a, hβg y a, Polynomial.eval₂_add]

end BMSZ.Theory.LeviExtension.Effective
