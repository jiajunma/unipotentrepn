import CombUnipotent.LeviExtension.PuncturedPolynomialCoefficient
import CombUnipotent.LeviExtension.LaurentCartanAction
import CombUnipotent.Analysis.IntegralThetaIdeal
import Mathlib.Algebra.Polynomial.Roots

/-! # Coefficients in the output ideal force the mapped polynomial to vanish -/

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

/-- Coefficients in the output ideal force the mapped polynomial to vanish. -/
theorem punctured_polynomial_zero (hk : ∀ q ∈ output Q xs, φ q = 0) (h : ∀ y ∈ Q.p, Below y xs → ∀ a : ℂ, p.eval₂ (ev y) a = 0) : p.eval₂ φ.toRingHom z = 0 := by
  have hpoly : ∀ i : ℕ, p.coeff i ∈ output Q xs := by
    intro i
    change ∀ y ∈ Q.p, Below y xs → ev y (p.coeff i) = 0
    intro y hy hBelow
    have hm : p.map (ev y) = 0 := by
      apply Polynomial.funext
      intro a
      rw [Polynomial.eval_map, h y hy hBelow a]
      simp
    have hi := congrArg (fun q : Polynomial ℂ => q.coeff i) hm
    simpa using hi
  have hmap : p.map φ.toRingHom = 0 := by
    apply Polynomial.ext
    intro i
    simpa using hk (p.coeff i) (hpoly i)
  rw [Polynomial.eval₂_eq_eval_map, hmap]
  simp

end BMSZ.Theory.LeviExtension.Effective
