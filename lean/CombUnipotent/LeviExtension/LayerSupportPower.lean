import CombUnipotent.LeviExtension.LayerSupportReduced
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # A power of the layer support ideal lies in the target ideal -/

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
    {J : Ideal (MvPolynomial ι ℂ)}

theorem layer_support_power
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [k]))
    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b → f ∈ J)
    (hf : ∀ i : ι,
      (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) ∈ J) :
    ∃ n : ℕ, layerSupportIdeal b (glInduce o xs [k]) ^ n ≤ J ⊔ Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)} := by
  have hred :
      layerSupportIdeal b (glInduce o xs [k]) ≤
        (J ⊔ Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)}).radical :=
    layer_support_reduced (b := b) (ht := ht) hp he hc hi hf
  exact Ideal.exists_pow_le_of_le_radical_of_fg hred
    (Ideal.fg_of_isNoetherianRing _)

end BMSZ.Theory.LeviExtension.Effective
