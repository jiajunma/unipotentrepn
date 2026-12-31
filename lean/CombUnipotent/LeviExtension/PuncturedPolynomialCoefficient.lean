import CombUnipotent.LeviExtension.PuncturedPolynomialPoint
import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.Analysis.IntegralThetaIdeal
import Mathlib.Algebra.Polynomial.Roots

/-! # Vanishing of every mapped polynomial implies vanishing of its coefficients -/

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

/-- Vanishing of every mapped polynomial implies vanishing of its coefficients. -/
theorem punctured_polynomial_coefficient (h : ∀ y ∈ Q.p, Below y xs → ∀ a : ℂ, p.eval₂ (ev y) a = 0) : ∀ i : ℕ, p.coeff i ∈ output Q xs := by
  intro i
  change ∀ y ∈ Q.p, Below y xs → ev y (p.coeff i) = 0
  intro y hy hBelow
  have H : p.map (ev y) = (0 : Polynomial ℂ) := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_map]
    simpa using h y hy hBelow a
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff i) H
  simpa [Polynomial.coeff_map] using hc

end BMSZ.Theory.LeviExtension.Effective
