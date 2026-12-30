import CombUnipotent.LeviExtension.PolynomialChartRank
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.TotalChartField

/-! # Compare the field rank on the ambient chart with polynomial evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)
    {C F Ω : Type} [CommRing C] [Algebra (MvPolynomial ι ℂ) C] [Field F]
    [Field Ω] [Algebra ℂ Ω] [Algebra F Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compare the field rank on the ambient chart with polynomial evaluation -/
theorem ambient_chart_comparison
    (N : Type) [AddCommGroup N] [Module (target u c d) N]
    (γ : MvPolynomial ι ℂ →ₐ[ℂ] target u c d)
    (hγ : ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      γ (matrixChartPresentation U b p) = MvPolynomial.aeval (totalCoefficient u c d) p)
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry U none)) C]
    (hunit : IsUnit (γ (matrixChartPolynomial b (matrixChartEntry U none))))
    (ψ : C →+* F) (x : Ω ⊗[ℂ] X) (c₀ : Ω)
    (hℂ : ∀ z : ℂ, algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (MvPolynomial.C z))) = algebraMap ℂ Ω z)
    (hc : algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (matrixChartPolynomial b (matrixChartEntry U none)))) = c₀)
    (hx : ∀ l : Dual ℂ X, algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l x) :
    let P := MvPolynomial (Option (Dual ℂ X)) ℂ
    let f : P →ₐ[ℂ] target u c d := MvPolynomial.aeval (totalCoefficient u c d)
    letI : Module C N := Module.compHom N
      (IsLocalization.Away.lift (S := C) (g := γ.toRingHom)
        (matrixChartPolynomial b (matrixChartEntry U none)) hunit)
    letI : Module P N := Module.compHom N f.toRingHom
    letI : Algebra P Ω := (MvPolynomial.aeval (totalValue x c₀)).toRingHom.toAlgebra
    puncture_rank N ψ = finrank Ω (Ω ⊗[P] N) := by
  dsimp only
  exact polynomial_chart_rank
    (P := MvPolynomial (Option (Dual ℂ X)) ℂ)
    (A := MvPolynomial ι ℂ) (C := C) (D := target u c d)
    (F := F) (Ω := Ω) (N := N)
    (matrixChartPresentation U b).toRingHom (matrix_chart_surjective U b)
    γ.toRingHom (matrixChartPolynomial b (matrixChartEntry U none)) hunit
    (MvPolynomial.aeval (totalCoefficient u c d)).toRingHom
    (fun p => hγ p) ψ
    (MvPolynomial.aeval (totalValue x c₀)).toRingHom
    (total_chart_field U b ψ x c₀ hℂ hc hx)

end BMSZ.Theory.LeviExtension.Effective
