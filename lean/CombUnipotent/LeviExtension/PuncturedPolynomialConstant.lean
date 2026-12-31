import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # A constant polynomial witnesses the punctured polynomial lift of a scalar -/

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

/-- A constant polynomial witnesses the punctured polynomial lift of a scalar. -/
theorem punctured_polynomial_constant (c : ℂ) : polynomialLift Q φ z α β (MvPolynomial.C c) := by
  unfold polynomialLift
  refine ⟨Polynomial.C (MvPolynomial.C c), ?_, ?_⟩
  · rw [Polynomial.eval₂_C]
    calc
      α (MvPolynomial.C c) = algebraMap ℂ Ω c := by
        simpa using α.commutes c
      _ = φ.toRingHom (MvPolynomial.C c) := by
        symm
        simpa using φ.commutes c
  · intro y a
    rw [Polynomial.eval₂_C]
    calc
      β y a (MvPolynomial.C c) = c := by
        simpa using (β y a).commutes c
      _ = ev y.val (MvPolynomial.C c) := by
        symm
        simp [ev]

end BMSZ.Theory.LeviExtension.Effective
