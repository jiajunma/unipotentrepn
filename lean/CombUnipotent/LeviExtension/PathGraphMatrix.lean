import CombUnipotent.LeviExtension.PathGraphImage
import CombUnipotent.LeviExtension.PathSeriesComparison
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Construct the index equivalence and compare the matrix characters -/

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

/-- Construct the index equivalence and compare the matrix characters. -/
theorem path_graph_matrix [FiniteDimensional ℂ X] [Fintype J] [Fintype D] {m : ℕ}
    (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y : B, v y = 0 → (g (MvPowerSeries.X none)) ^ (m + m) * y ∈ I)
    (hg : common_section v g.toRingHom)
    (hI : ∀ a : D, I ≤ RingHom.ker (p a).toRingHom)
    (ht : ∀ a : D, p a (g (MvPowerSeries.X none)) = MvPowerSeries.X ())
    (hw : ∀ (a : D) (w : α), p a (g (MvPowerSeries.X (some w))) = 0)
    (hi : Function.Injective p)
    (hcard : Fintype.card D = Fintype.card J)
    (hℂ : ∀ c : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C c) = Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) c)))
    (hδ : ∀ q : MvPolynomial ι ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) q = Ideal.Quotient.mk I (δ q))
    (Y : D → Ω ⊗[ℂ] X)
    (hY : ∀ (a : D) (l : Dual ℂ X),
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        (((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom)
          (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
        read l (Y a)) :
    ∃ e : D ≃ J, ∀ a : D, chartSeriesPoint α U b (Ω := Ω) v I hj (e a) = Y a := by
  obtain ⟨e, hp⟩ := path_graph_image α v I g p hb hk hg hI ht hw hi hcard
  exact ⟨e, path_series_comparison α U b (Ω := Ω) v I hj g.toRingHom δ _ hg hℂ hδ e hp Y hY⟩

end BMSZ.Theory.LeviExtension.Effective
