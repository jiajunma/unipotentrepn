import CombUnipotent.LeviExtension.ChartParameterFormula
import CombUnipotent.LeviExtension.FibreLayerFamily
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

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

/-- Transport the global special layers through the translated completion and the Cartan quotient. -/
theorem chart_layer_complete
    (hK : ∀ f : MvPolynomial ι ℂ, centeredChartShift b (u, 0) f ∈ image_equations T xs k b →
      f ∈ Module.annihilator (MvPolynomial ι ℂ) M)
    (hJ : ∀ i : ι, centeredChartShift b (-(u, (0 : ℂ)))
      (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) ∈
      Module.annihilator (MvPolynomial ι ℂ) M)
    (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ) (d : ℕ → ℕ)
    {S : Type} [CommRing S] (η : S →+* image_completion T xs k b)
    (z : image_completion T xs k b) (hz : z = image_class T xs k b (matrixChartPolynomial b (matrixChartEntry Q.g none))) :
    let B := image_completion T xs k b
    let J := cartan_equations T xs k b
    let δ := (image_class T xs k b).comp (centeredChartShift b (u, 0))
    (
        letI : Algebra (MvPolynomial ι ℂ) B := δ.toRingHom.toAlgebra
        letI : Module (MvPolynomial ι ℂ) B := Algebra.toModule
        letI : Algebra S B := η.toAlgebra
        ∀ i < n, Nonempty (Basis (Fin (d i)) S
          (B ⊗[MvPolynomial ι ℂ] (Layer (QuotSMulTop (matrixChartPolynomial b (matrixChartEntry Q.g none)) M) I i)))) →
      ∀ i < n, Nonempty (affine_layer_basis M
        ((Ideal.Quotient.mk J).comp δ.toRingHom) ((Ideal.Quotient.mk J).comp η)
        (Ideal.Quotient.mk J z) (I.map ((Ideal.Quotient.mk J).comp δ.toRingHom)) i (d i)) := by
  let π : MvPolynomial ι ℂ →+* projected_ring T xs k b :=
    (Ideal.Quotient.mk (image_equations T xs k b)).comp
      (centeredChartShift b (u, 0)).toRingHom
  have hc : ∀ f : MvPolynomial ι ℂ,
      ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom f =
        algebraMap (projected_ring T xs k b) (image_completion T xs k b) (π f) := by
    intro f
    exact chart_parameter_compatibility (b := b) (u := u) f
  have hs : Function.Surjective π := by
    simpa only [π] using
      (chart_parameter_surjective (T := T) (xs := xs) (k := k) (b := b) (u := u))
  have hk : RingHom.ker π ≤ Module.annihilator (MvPolynomial ι ℂ) M := by
    simpa only [π] using (chart_parameter_image (M := M) hK)
  letI : Module.Flat (projected_ring T xs k b) (image_completion T xs k b) :=
    chart_parameter_extend
  exact fibre_family
    (A := MvPolynomial ι ℂ) (R := projected_ring T xs k b)
    (B := image_completion T xs k b) (N := M) (S := S)
    π ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom
    η hc hs hk (cartan_equations T xs k b)
    (chart_parameter_equations (M := M) hJ)
    (matrixChartPolynomial b (matrixChartEntry Q.g none)) I n d z
    (hz.trans (chart_parameter_entry (Q := Q) (T := T) (xs := xs) (k := k)
      (b := b) (u := u)).symm)

end BMSZ.Theory.LeviExtension.Effective
