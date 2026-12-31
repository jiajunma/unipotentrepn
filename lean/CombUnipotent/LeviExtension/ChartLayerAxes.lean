import CombUnipotent.LeviExtension.ChartParameterFormula
import CombUnipotent.LeviExtension.FibreLayerFamily
import CombUnipotent.Orbit.Eigenflag.OrbitAxes
import CombUnipotent.LeviExtension.ChartLayerComplete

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
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

/-- Use the orbit axes and the time coordinate of the actual pencil chart. -/
theorem chart_layer_axes
    (hK : ∀ f : MvPolynomial ι ℂ, centeredChartShift b (u, 0) f ∈ image_equations T xs k b →
      f ∈ Module.annihilator (MvPolynomial ι ℂ) M)
    (hJ : ∀ i : ι, centeredChartShift b (-(u, (0 : ℂ)))
      (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) ∈
      Module.annihilator (MvPolynomial ι ℂ) M)
    (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ) (d : ℕ → ℕ)
    (r : ℕ) (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] image_completion T xs k b)
    (hg : g (MvPowerSeries.X none) = image_class T xs k b (matrixChartPolynomial b (matrixChartEntry Q.g none))) :
    let B := image_completion T xs k b
    let J := cartan_equations T xs k b
    let δ := (image_class T xs k b).comp (centeredChartShift b (u, 0))
    let η := g.toRingHom.comp (orbit_section (Fin r)).toRingHom
    (
      letI : Algebra (MvPolynomial ι ℂ) B := δ.toRingHom.toAlgebra
      letI : Module (MvPolynomial ι ℂ) B := Algebra.toModule
      letI : Algebra (MvPowerSeries (Fin r) ℂ) B := η.toAlgebra
      ∀ i < n, Nonempty (Basis (Fin (d i)) (MvPowerSeries (Fin r) ℂ)
        (B ⊗[MvPolynomial ι ℂ]
          (Layer (QuotSMulTop (matrixChartPolynomial b (matrixChartEntry Q.g none)) M) I i)))
    ) →
      ∀ i < n, Nonempty (affine_layer_basis M
        ((Ideal.Quotient.mk J).comp δ.toRingHom) ((Ideal.Quotient.mk J).comp η)
        (Ideal.Quotient.mk J (g (MvPowerSeries.X none)))
        (I.map ((Ideal.Quotient.mk J).comp δ.toRingHom)) i (d i)) := by
  exact chart_layer_complete (u := u) (M := M) hK hJ I n d
    (η := g.toRingHom.comp (orbit_section (Fin r)).toRingHom)
    (z := g (MvPowerSeries.X none)) hg

end BMSZ.Theory.LeviExtension.Effective
