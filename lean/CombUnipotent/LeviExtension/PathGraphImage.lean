import CombUnipotent.LeviExtension.PathGraphAssignment
import CombUnipotent.LeviExtension.PathGraphCoverage
import CombUnipotent.LeviExtension.PathGraphTime
import CombUnipotent.LeviExtension.PathSeriesLift
import CombUnipotent.LeviExtension.PathGraphLift
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # The path characters are carried onto the graph series by a cardinality-forced bijection -/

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

/-- The path characters are carried onto the graph series by a cardinality-forced bijection. -/
theorem path_graph_image [Fintype J] [Fintype D] {m : ℕ}
    (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (m + m) * y ∈ I)
    (hg : common_section v g.toRingHom)
    (hI : ∀ a, I ≤ RingHom.ker (p a).toRingHom)
    (ht : ∀ a, p a (g (MvPowerSeries.X none)) = MvPowerSeries.X ())
    (hw : ∀ a (w : α), p a (g (MvPowerSeries.X (some w))) = 0)
    (hi : Function.Injective p)
    (hcard : Fintype.card D = Fintype.card J) :
    ∃ e : D ≃ J, ∀ (a : D) (y : B),
      ((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom) y =
        transverse_series α (v y (e a)) := by
  classical
  let χ : D → B →+* FractionRing (MvPowerSeries Unit ℂ) :=
    fun a => (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom
  have hI' : ∀ a, I ≤ RingHom.ker (χ a) := by
    intro a
    exact path_graph_lift (p a) I (hI a)
  have hz : ∀ a, χ a (g (MvPowerSeries.X none)) ≠ (0 : FractionRing (MvPowerSeries Unit ℂ)) := by
    intro a
    exact path_graph_time α g (p a) (ht a) (hw a)
  have ht' : ∀ a r, χ a (g.toRingHom r) = transverse_series α r := by
    intro a r
    exact path_series_lift α g (p a) (ht a) (hw a) r
  have hi' : Function.Injective χ := by
    exact path_graph_assignment (p := p) hi
  have h := path_graph_coverage v g.toRingHom (g (MvPowerSeries.X none)) I χ (transverse_series α) hb hk hI' hz hg ht' hi' hcard
  simpa [χ] using h

end BMSZ.Theory.LeviExtension.Effective
