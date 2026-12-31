import CombUnipotent.LeviExtension.PuncturedPolynomialInduction
import CombUnipotent.LeviExtension.PuncturedPolynomialKernel
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # Induction constructs a lift to which the punctured vanishing theorem applies -/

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

/-- Induction constructs a lift to which the punctured vanishing theorem applies. -/
theorem punctured_polynomial_formula (hk : ∀ q ∈ output Q xs, φ q = 0) (hx : ∀ i : σ, polynomialLift Q φ z α β (MvPolynomial.X i)) (h : ∀ (y : ↥Q.p), Below y.val xs → ∀ a : ℂ, β y a f = 0) : α f = 0 := by
  exact punctured_polynomial_kernel (z := z) hk (punctured_polynomial_induction hx f) h

end BMSZ.Theory.LeviExtension.Effective
