import CombUnipotent.LeviExtension.PathGraphMatrix
import CombUnipotent.LeviExtension.PathGraphRead
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # The read injectivity and matrix equivalence yield the desired indexed equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {X ι : Type} [AddCommGroup X] [Module ℂ X]
    (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {B J Ω : Type} [CommRing B] [Algebra ℂ B] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)] (hj : I ≤ RingHom.ker v)
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (δ : MvPolynomial ι ℂ →+* B)
    {D : Type} (p : D → B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The read injectivity and matrix equivalence yield the desired indexed equivalence. -/
theorem path_series_equiv [FiniteDimensional ℂ X] [Fintype J] [Fintype D] {m : ℕ}
    (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y : B, v y = 0 → g (MvPowerSeries.X none) ^ (m + m) * y ∈ I)
    (hg : common_section v g.toRingHom)
    (hI : ∀ a : D, I ≤ RingHom.ker (p a).toRingHom)
    (ht : ∀ a : D, p a (g (MvPowerSeries.X none)) = MvPowerSeries.X ())
    (hw : ∀ a : D, ∀ w : α, p a (g (MvPowerSeries.X (some w))) = 0)
    (hcard : Fintype.card D = Fintype.card J)
    (hℂ : ∀ c : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C c) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) c)))
    (hδ : ∀ q : MvPolynomial ι ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) q =
      Ideal.Quotient.mk I (δ q))
    (Y : D → Ω ⊗[ℂ] X)
    (hY : ∀ a : D, ∀ l : Dual ℂ X,
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
          (((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp
            (p a).toRingHom) (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
        read l (Y a))
    (hsep : Function.Injective Y) :
    ∃ e : D ≃ J, ∀ a : D, chartSeriesPoint α U b (Ω := Ω) v I hj (e a) = Y a := by
  have hi : Function.Injective p := path_graph_read U b δ p Y hY hsep
  exact path_graph_matrix α U b (Ω := Ω) v I hj g δ p hb hk hg hI ht hw hi hcard hℂ hδ Y hY

end BMSZ.Theory.LeviExtension.Effective
