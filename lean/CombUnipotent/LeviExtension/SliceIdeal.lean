import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceVanish
import CombUnipotent.LeviExtension.SliceRestore
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.LayerSupportKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]

    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {z : C.g} {f : MvPolynomial ι ℂ} {y : C.g × ℂ}

/-- Translation identifies the full reduced support ideal. -/
theorem slice_ideal
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (z : C.g) (ys : DualPart) :
    (layerSupportIdeal b ys).map (centeredChartShift b (z, (0 : ℂ))).toRingHom = Ideal.span (vanishing_set b (signedLocus C z.val ys)) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change (centeredChartShift b (z, (0 : ℂ))) f ∈
      Ideal.span (vanishing_set b (signedLocus C z.val ys))
    exact Ideal.subset_span (slice_vanish (b := b) (ys := ys) z hf)
  · apply Ideal.span_le.mpr
    intro f hf
    have hinv :
        (centeredChartShift b (z, (0 : ℂ)))
            (centeredChartShift b (-(z, (0 : ℂ))) f) = f :=
      (centered_chart_inverse b (z, (0 : ℂ))).2 f
    have hm : (centeredChartShift b (z, (0 : ℂ)))
          (centeredChartShift b (-(z, (0 : ℂ))) f) ∈
        (layerSupportIdeal b ys).map (centeredChartShift b (z, (0 : ℂ))).toRingHom :=
      Ideal.mem_map_of_mem (f := (centeredChartShift b (z, (0 : ℂ))).toRingHom)
        (slice_restore (b := b) (ys := ys) (z := z) hf)
    rwa [hinv] at hm

end BMSZ.Theory.LeviExtension.Effective
