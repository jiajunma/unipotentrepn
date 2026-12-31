import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.ChartParameterEntry
import CombUnipotent.LeviExtension.ChartParameterRegular
import CombUnipotent.LeviExtension.ChartParameterSurjective
import CombUnipotent.LeviExtension.ChartParameterCompatibility
import CombUnipotent.LeviExtension.ChartParameterExtend
import CombUnipotent.LeviExtension.ChartParameterImage
import CombUnipotent.LeviExtension.ChartParameterEquations
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Apply chart parameter regularity to the translated polynomial quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC
open scoped Classical
open scoped TensorProduct
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {xs : DualPart} {k : ℕ}
    [Fintype ι] [DecidableEq ι] {b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
    {u : ↥Q.g}

/-- Apply chart parameter regularity to the translated polynomial quotient. -/
theorem chart_parameter_formula
    (hK : ∀ f : MvPolynomial ι ℂ, centeredChartShift b (u, 0) f ∈ image_equations T xs k b →
      f ∈ Module.annihilator (MvPolynomial ι ℂ) M)
    (hJ : ∀ i : ι, centeredChartShift b (-(u, (0 : ℂ)))
      (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) ∈
      Module.annihilator (MvPolynomial ι ℂ) M)
    (ht : ∀ x : M, (matrixChartPolynomial b (matrixChartEntry Q.g none)) • x = 0 → x = 0) :
    let B := image_completion T xs k b
    let I := cartan_equations T xs k b
    let δ := (image_class T xs k b).comp (centeredChartShift b (u, 0))
    letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
    letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
    ∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] M,
      (Ideal.Quotient.mk I (image_class T xs k b (matrixChartPolynomial b (matrixChartEntry Q.g none)))) • x = 0 → x = 0 := by
  let π : MvPolynomial ι ℂ →+* projected_ring T xs k b :=
    (Ideal.Quotient.mk (image_equations T xs k b)).comp
      (centeredChartShift b (u, 0)).toRingHom
  have hc : ∀ f : MvPolynomial ι ℂ,
      ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom f =
        algebraMap (projected_ring T xs k b) (image_completion T xs k b) (π f) := by
    intro f
    exact chart_parameter_compatibility f
  have hs : Function.Surjective π := chart_parameter_surjective
  have hk : RingHom.ker π ≤
      Module.annihilator (MvPolynomial ι ℂ) M :=
    chart_parameter_image hK
  letI : Module.Flat (projected_ring T xs k b) (image_completion T xs k b) :=
    chart_parameter_extend
  have hreg := chart_parameter_regular
    (π := π)
    (δ := ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom)
    (J := cartan_equations T xs k b)
    hc hs hk (chart_parameter_equations hJ) ht
  simpa only [chart_parameter_entry] using hreg

end BMSZ.Theory.LeviExtension.Effective
