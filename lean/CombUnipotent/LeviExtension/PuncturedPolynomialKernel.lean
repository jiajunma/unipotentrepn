import CombUnipotent.LeviExtension.PuncturedPolynomialZero
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # A polynomial lift whose restricted values vanish has vanishing image -/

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

/-- A polynomial lift whose restricted values vanish has vanishing image. -/
theorem punctured_polynomial_kernel (hk : ∀ q ∈ output Q xs, φ q = 0) (hf : polynomialLift Q φ z α β f) (h : ∀ y : ↥Q.p, Below y.val xs → ∀ a : ℂ, β y a f = 0) : α f = 0 := by
  unfold polynomialLift at hf
  obtain ⟨P, hα, hβ⟩ := hf
  have hP : ∀ y ∈ Q.p, Below y xs → ∀ a : ℂ, P.eval₂ (ev y) a = 0 := by
    intro y hy hyB a
    let y' : ↥Q.p := ⟨y, hy⟩
    have hy'B : Below y'.val xs := hyB
    have hvanish : β y' a f = 0 := h y' hy'B a
    exact (hβ y' a).symm.trans hvanish
  have heval : P.eval₂ φ.toRingHom z = 0 :=
    punctured_polynomial_zero (p := P) (z := z) hk hP
  exact hα.trans heval

end BMSZ.Theory.LeviExtension.Effective
