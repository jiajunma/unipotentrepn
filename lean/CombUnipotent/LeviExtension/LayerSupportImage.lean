import CombUnipotent.LeviExtension.LayerSupportShift
import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # The shifted algebra homomorphism yields the required incidence point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct

theorem layer_support_image
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {T : End ℂ V} {xs : DualPart} {k : ℕ}
    {x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ}
    (ht : T ∈ Q.p)
    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b →
        x f = 0) :
    base_pair b x + -(⟨T, ht.1⟩, (0 : ℂ)) ∈ incidence_image Q T xs k := by
  classical
  let u : Q.g × ℂ := (⟨T, ht.1⟩, (0 : ℂ))
  let x' : MvPolynomial ι ℂ →ₐ[ℂ] ℂ := x.comp (centeredChartShift b (-u))
  have hker : image_equations T xs k b ≤ RingHom.ker x'.toRingHom := by
    intro f hf
    change x (centeredChartShift b (-u) f) = 0
    apply hi (centeredChartShift b (-u) f)
    change centeredChartShift b u (centeredChartShift b (-u) f) ∈ image_equations T xs k b
    rw [(centered_chart_inverse b u).2 f]
    exact hf
  have hx' : base_pair b x' ∈ incidence_image Q T xs k :=
    (image_point (b := b) (x := x') (xs := xs) (k := k) ht.1).mp hker
  have hcomp : x' = MvPolynomial.aeval (b (base_pair b x + -u)) :=
    layer_support_shift (b := b) (x := x) (-u)
  have hbase : base_pair b x' = base_pair b x + -u := by
    rw [hcomp]
    exact base_pair_eval b _
  rw [hbase] at hx'
  exact hx'

end BMSZ.Theory.LeviExtension.Effective
