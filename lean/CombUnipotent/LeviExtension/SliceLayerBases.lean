import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceDenominator
import CombUnipotent.LeviExtension.SliceComponent
import CombUnipotent.LeviExtension.SliceReduced
import CombUnipotent.LeviExtension.SliceLocalized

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
    {C : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 430000

/-- A single principal open gives all completed special layer bases at the chosen signed component. -/
theorem slice_layer_bases
    [Module.Finite (MvPolynomial ι ℂ) M]
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ys : DualPart) (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime] (n : ℕ) :
    ∃ R : MvPolynomial ι ℂ, R ∉ J ∧
    ∀ (T : End ℂ V)
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (xs : DualPart) (k : ℕ) (P : Submodule ℂ V)
    (hP : admissible C T xs k P)
    (r : ℕ)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (Fin r → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (W : Fin r → MvPolynomial ι ℂ)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] (image_completion T xs k b))
    (hg : ∀ i, g (MvPowerSeries.X (some i)) = (image_class T xs k b) (W i))
    (j : End ℂ V →ₗ[ℂ] (C.g × ℂ))
    (d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (hJ : ∀ f ∈ J, near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0)),
    MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) R ≠ 0 →
    completedLayerBases M b T ht xs k (layerSupportIdeal b ys) n r g (componentRank (MvPolynomial ι ℂ ⧸ J) M (matrixChartPolynomial b (matrixChartEntry C.g none)) (layerSupportIdeal b ys)) := by
  classical
  obtain ⟨R, hR, hbase⟩ :=
    slice_denominator (M := M) J
      (matrixChartPolynomial b (matrixChartEntry C.g none))
      (layerSupportIdeal b ys) n
  refine ⟨R, hR, ?_⟩
  intro T ht hc xs k P hP r w p W hp hw g hg j d hj hd hJ hne
  let B := image_completion T xs k b
  let δ := (image_class T xs k b).comp
    (centeredChartShift b (⟨T, ht.1⟩, 0))
  let η := g.toRingHom.comp (orbit_section (Fin r)).toRingHom
  letI : Algebra (MvPolynomial ι ℂ) B := δ.toRingHom.toAlgebra
  letI : Module (MvPolynomial ι ℂ) B := Algebra.toModule
  letI : Algebra (MvPowerSeries (Fin r) ℂ) B := η.toAlgebra
  apply hbase B (MvPowerSeries (Fin r) ℂ)
  · change IsUnit (δ R)
    exact slice_localized (b := b) ht xs k R hne
  · intro f hf
    change Ideal.Quotient.mk
      ((layerSupportIdeal b ys).map δ.toRingHom) (δ f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (slice_component (b := b) ht hc hp hw hP hj hd f (hJ f hf))
  · change Function.Bijective
      ((Ideal.Quotient.mk ((layerSupportIdeal b ys).map δ.toRingHom)).comp η)
    exact slice_reduced (b := b) ht hc hp hw hP g hg

end BMSZ.Theory.LeviExtension.Effective
