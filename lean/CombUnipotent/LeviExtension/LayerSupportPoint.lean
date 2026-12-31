import CombUnipotent.LeviExtension.LayerSupportKernel
import CombUnipotent.LeviExtension.LayerSupportFixed
import CombUnipotent.LeviExtension.LayerSupportBound
import CombUnipotent.LeviExtension.LayerSupportParameter
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # The original point is a factor of the layer-support infimum -/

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

theorem layer_support_point
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [k]))

    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b → x f = 0)

    (hf : ∀ i : ι,
      x (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) = 0)
    (hz : x (matrixChartPolynomial b (matrixChartEntry Q.g none)) = 0) :
    layerSupportIdeal b (glInduce o xs [k]) ≤ RingHom.ker x.toRingHom := by
  classical
  have hB1 : (base_pair b x).1.val ∈ Q.p :=
    layer_support_fixed (b := b) (ht := ht) (x := x) (hf := hf)
  have hBelow : Below (base_pair b x).1.val (glInduce o xs [k]) :=
    layer_support_bound (b := b) (x := x) (ht := ht) (hp := hp) (he := he)
      (hc := hc) (hi := hi) (hz := hz)
  have hB2 : (base_pair b x).2 = 0 := by
    rw [← layer_support_parameter (b := b) (x := x)]
    exact hz
  let yB : {y : Q.g × ℂ //
      y.1.val ∈ Q.p ∧ Below y.1.val (glInduce o xs [k]) ∧ y.2 = 0} :=
    ⟨base_pair b x, hB1, hBelow, hB2⟩
  have hyB : yB.val = base_pair b x := rfl
  unfold layerSupportIdeal
  refine le_trans (iInf_le _ yB) ?_
  rw [hyB, eval_base_pair b x]

end BMSZ.Theory.LeviExtension.Effective
