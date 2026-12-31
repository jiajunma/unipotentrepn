import CombUnipotent.LeviExtension.LayerSupportPoint
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # Reduce radical containment to points and force a central-layer point -/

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

theorem layer_support_reduced
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [k]))
    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T,ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b → f ∈ J)
    (hf : ∀ i : ι,
      (centeredChartShift b (-(⟨T,ht.1⟩, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) ∈ J) :
    layerSupportIdeal b (glInduce o xs [k]) ≤ (J ⊔ Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)}).radical := by
  refine radical_of_points ℂ ?_
  intro χ hχ
  obtain ⟨hJ, hspan⟩ := sup_le_iff.mp hχ
  have hmem : matrixChartPolynomial b (matrixChartEntry Q.g none) ∈
      Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)} := by
    simp
  have hz : χ (matrixChartPolynomial b (matrixChartEntry Q.g none)) = 0 :=
    hspan hmem
  refine layer_support_point (b := b) (x := χ) (ht := ht) hp he hc ?_ ?_ hz
  · intro f hf'
    exact hJ (hi f hf')
  · intro i
    exact hJ (hf i)

end BMSZ.Theory.LeviExtension.Effective
