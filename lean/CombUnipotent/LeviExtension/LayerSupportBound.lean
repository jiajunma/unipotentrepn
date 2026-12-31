import CombUnipotent.LeviExtension.LayerSupportImage
import CombUnipotent.LeviExtension.LayerSupportParameter
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # The base point satisfies the induced layer support bound -/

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

theorem layer_support_bound
    (ht : T ∈ Q.p)
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [k]))
    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b → x f = 0)
    (hz : x (matrixChartPolynomial b (matrixChartEntry Q.g none)) = 0) :
    Below (base_pair b x).1.val (glInduce o xs [k]) := by
  let u : Q.g × ℂ := (⟨T, ht.1⟩, (0 : ℂ))
  have htime : (base_pair b x).2 = 0 := by
    exact (layer_support_parameter (b := b) (x := x)).symm.trans hz
  have himage :
      base_pair b x + -u ∈ incidence_image Q T xs k := by
    exact layer_support_image (b := b) (x := x) (T := T) (xs := xs) (k := k) ht hi
  have htime' : (base_pair b x + -u).2 = 0 := by
    change (base_pair b x).2 + -(0 : ℂ) = 0
    simp [htime]
  have hcentral :
      base_pair b x + -u ∈ central_locus Q T xs k := by
    exact ⟨himage, htime'⟩
  intro n
  have hbound := central_locus_bound hp he ht.1 hc _ hcentral n
  have hshift :
      T + (base_pair b x + -u).1.val = (base_pair b x).1.val := by
    change T + ((base_pair b x).1.val + -T) = (base_pair b x).1.val
    abel
  rw [hshift] at hbound
  exact le_trans hbound (le_of_eq (hc n))

end BMSZ.Theory.LeviExtension.Effective
