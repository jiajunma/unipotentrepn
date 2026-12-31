import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.Analysis.IntegralThetaIdeal
import Mathlib.Algebra.Polynomial.Roots

/-! # Pointwise evaluations determine the mapped polynomial -/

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

/-- Pointwise evaluations determine the mapped polynomial. -/
theorem punctured_polynomial_point {y : End ℂ V} (h : ∀ a : ℂ, p.eval₂ (ev y) a = 0) : p.map (ev y) = (0 : Polynomial ℂ) := by
  apply Polynomial.funext
  intro a
  rw [Polynomial.eval_map, h a, Polynomial.eval_zero]

end BMSZ.Theory.LeviExtension.Effective
