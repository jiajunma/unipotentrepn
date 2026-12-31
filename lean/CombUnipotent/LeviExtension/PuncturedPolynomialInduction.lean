import CombUnipotent.LeviExtension.PuncturedPolynomialConstant
import CombUnipotent.LeviExtension.PuncturedPolynomialAdd
import CombUnipotent.LeviExtension.PuncturedPolynomialMul
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # Lift every multivariate polynomial by induction on its coefficients, additions, and coordinate multiplications -/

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

/-- Lift every multivariate polynomial by induction on its coefficients, additions, and coordinate multiplications. -/
theorem punctured_polynomial_induction (hx : ∀ i : σ, polynomialLift Q φ z α β (MvPolynomial.X i)) : ∀ f : MvPolynomial σ ℂ, polynomialLift Q φ z α β f := by
  intro f
  exact MvPolynomial.induction_on f
    (fun c => punctured_polynomial_constant (Q := Q) (φ := φ) (z := z) (α := α) (β := β) c)
    (fun g h hg hh => punctured_polynomial_add hg hh)
    (fun g i hg => punctured_polynomial_mul hg (hx i))

end BMSZ.Theory.LeviExtension.Effective
