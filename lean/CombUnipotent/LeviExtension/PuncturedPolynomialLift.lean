import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.Analysis.IntegralThetaIdeal
import Mathlib.Algebra.Polynomial.Roots

/-! # A polynomial in the parameter representing both the symbol and all middle evaluations -/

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

/-- A polynomial in the parameter representing both the symbol and all middle evaluations -/
def polynomialLift (Q : ClassicalSpace V) (φ : Poly V →ₐ[ℂ] Ω) (z : Ω)
    (α : MvPolynomial σ ℂ →ₐ[ℂ] Ω)
    (β : ↥Q.p → ℂ → MvPolynomial σ ℂ →ₐ[ℂ] ℂ)
    (f : MvPolynomial σ ℂ) : Prop :=
  ∃ p : Polynomial (Poly V), α f = p.eval₂ φ.toRingHom z ∧
    ∀ (y : ↥Q.p) (a : ℂ), β y a f = p.eval₂ (ev y.val) a

end BMSZ.Theory.LeviExtension.Effective
