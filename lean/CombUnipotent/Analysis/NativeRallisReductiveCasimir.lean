import CombUnipotent.Analysis.NativeRallisReductiveAxis
import CombUnipotent.Analysis.NativeRallisReductiveTensor

/-! # The Casimir commutes with the full group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E} [ContinuousSMul ℂ E]

theorem casimir_tensor :
    casimir c D = -(∑ i, lieAction c D (c.a i) * lieAction c D (c.axisDual i)) := by
  have hs (i) : lieAction c D (c.axisDual i) =
      if c.compact i then -(lieAction c D (c.a i)) else lieAction c D (c.a i) := by
    rw [Frame.axisDual,Frame.flip_axis,map_smul,Frame.sign]
    split <;> simp
  have he := signed_tensor (fun i ↦ c.compact i = true) (fun i ↦ lieAction c D (c.a i))
    (fun i ↦ lieAction c D (c.axisDual i)) hs
  rw [← he]
  simp only [lie_axis]
  rfl

theorem casimir_commutes [IsTopologicalGroup G] [FiniteDimensional ℝ R] [SeparatingDual ℂ E]
    (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ i, Generates π (M.chart.d i) (D i)) (g : G) :
    Commute (casimir c D) (π g).toLinearMap := by
  have ht (X : c.lie) :
      (π g).toLinearMap * lieAction c D (M.realAd g⁻¹ X) =
        lieAction c D X * (π g).toLinearMap := by
    rw [← covariance hs hd,← M.ad_mul,mul_inv_cancel,M.ad_one]
  rw [casimir_tensor]
  exact (central_tensor c.a c.axisDual (M.realAd g) (M.realAd g⁻¹)
    (M.basis_transfer g) (lieAction c D) _ (covariance hs hd g) ht).neg_left

end BMSZ.Analysis.OpenCell.Reductive
