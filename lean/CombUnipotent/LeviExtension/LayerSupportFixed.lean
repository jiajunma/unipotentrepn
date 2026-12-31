import CombUnipotent.LeviExtension.LayerSupportShift
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # Translate the given Cartan equations and apply the Cartan test -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {T : End ℂ V} {xs ys : DualPart} {o : Bool} {k : ℕ}
    {x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ}
    (ht : T ∈ Q.p)

theorem layer_support_fixed

    (hf : ∀ i : ι,
      x (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) = 0) :
    (base_pair b x).1.val ∈ Q.p := by
  let t₀ : Q.g × ℂ := (⟨T, ht.1⟩, (0 : ℂ))
  let u₀ : Q.g × ℂ := -t₀
  have hY : ∀ i : ι,
      MvPolynomial.aeval (b (base_pair b x + u₀))
          (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0 := by
    intro i
    calc
      MvPolynomial.aeval (b (base_pair b x + u₀))
            (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) =
          ((MvPolynomial.aeval (b (base_pair b x))).comp
            (centeredChartShift b u₀))
              (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) := by
            rw [centered_chart_eval b u₀ (base_pair b x)]
      _ = MvPolynomial.aeval (b (base_pair b x))
            (centeredChartShift b u₀
              (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) := rfl
      _ = x (centeredChartShift b u₀
              (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) := by
            rw [eval_base_pair b x]
      _ = 0 := by
            simpa [u₀, t₀] using hf i
  have hmem : T + (base_pair b x + u₀).1.val ∈ Q.p :=
    (cartan_equations_test (b := b) ht (base_pair b x + u₀)).mp hY
  have hident : T + (base_pair b x + u₀).1.val =
      (base_pair b x).1.val := by
    change T + ((base_pair b x).1.val + -T) = (base_pair b x).1.val
    abel
  rw [hident] at hmem
  exact hmem

end BMSZ.Theory.LeviExtension.Effective
