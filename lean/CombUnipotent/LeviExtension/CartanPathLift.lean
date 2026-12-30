import CombUnipotent.LeviExtension.ImageSeriesGraph
import CombUnipotent.LeviExtension.ImageSeriesTime
import CombUnipotent.LeviExtension.ImageSeriesOrbit
import CombUnipotent.LeviExtension.AffinePathInjective
import CombUnipotent.LeviExtension.AffinePathDifference
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Construct distinct paths on the completed Cartan image from the centred polynomial equations and recover their absolute entries -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi

variable {V Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Field Ω] [Algebra ℂ Ω] [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    {ι α Λ : Type} [Fintype ι] [DecidableEq ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct distinct paths on the completed Cartan image from the centred polynomial equations and recover their absolute entries. -/
theorem cartan_path_lift (hT : T ∈ C.p)
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] image_completion T xs k b)
    (W : α → MvPolynomial ι ℂ)
    (ht : g (MvPowerSeries.X none) =
      image_class T xs k b (matrixChartPolynomial b (matrixChartEntry C.g none)))
    (hw : ∀ w, g (MvPowerSeries.X (some w)) = image_class T xs k b (W w))
    (q : Λ → MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (hO : ∀ d i, origin Unit ℂ (q d (MvPolynomial.X i)) = 0)
    (hL : ∀ d, image_equations T xs k b ≤ RingHom.ker (q d).toRingHom)
    (hJ : ∀ d i, q d (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0)
    (hqt : ∀ d, q d (matrixChartPolynomial b (matrixChartEntry C.g none)) = MvPowerSeries.X ())
    (hqw : ∀ d w, q d (W w) = 0)
    (Y : Λ → Ω ⊗[ℂ] Module.End ℂ V)
    (hsep : Function.Injective Y)
    (hY : ∀ d, ∀ l : Dual ℂ (Module.End ℂ V),
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
          (q d (matrixChartPolynomial b (matrixChartEntry C.g (some l))))) =
        read l (Y d - ((1 : Ω) ⊗ₜ[ℂ] T))) :
    let δ := (image_class T xs k b).comp
      (centeredChartShift b (⟨T,hT.1⟩,0))
    δ (matrixChartPolynomial b (matrixChartEntry C.g none)) = g (MvPowerSeries.X none) ∧
    ∃ p : Λ → image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ,
      (∀ d f, p d (image_class T xs k b f) = q d f) ∧
      (∀ d, cartan_equations T xs k b ≤ RingHom.ker (p d).toRingHom) ∧
      (∀ d, p d (g (MvPowerSeries.X none)) = MvPowerSeries.X ()) ∧
      (∀ d w, p d (g (MvPowerSeries.X (some w))) = 0) ∧
      Function.Injective p ∧
      ∀ d, ∀ l : Dual ℂ (Module.End ℂ V),
        algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
          (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
            (p d (δ (matrixChartPolynomial b (matrixChartEntry C.g (some l)))))) =
          read l (Y d) := by
  classical
  let j := (IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
    (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ)))
  have hi : Function.Injective q :=
    affine_path_injective C.g b ⟨T, hT.1⟩ j q Y hY hsep
  obtain ⟨p, hp, hI, hinj⟩ :=
    image_series_graph T xs k b q hO hL hJ hi
  have htime : ∀ d, p d (g (MvPowerSeries.X none)) = MvPowerSeries.X () :=
    image_series_time T xs k b q g p hp _ ht hqt
  have horbit : ∀ d w, p d (g (MvPowerSeries.X (some w))) = 0 :=
    image_series_orbit T xs k b q g p hp W hw hqw
  refine ⟨?_, p, hp, hI, htime, horbit, hinj, ?_⟩
  · exact (centered_chart_section_time C.g b ⟨T, hT.1⟩
      (image_class T xs k b)).trans ht.symm
  · intro d l
    exact ((affine_path_difference C.g b ⟨T, hT.1⟩ (image_class T xs k b)
      (q d) (p d) j (hp d) (Y d)).mpr (hY d)) l

end BMSZ.Theory.LeviExtension.Effective
