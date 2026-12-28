import CombUnipotent.Theory.WavefrontGermSeparated

/-! # The two orders of contracting a compact kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (R : Evaluations K E Y) (D : KernelSeries K E Y)
variable [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]
    {W : K → K → E → (E →L[ℂ] ℂ) → ℂ}

theorem kernel_diagonal (h : Expands R D W) (x : E) (L : E →L[ℂ] ℂ) :
    HasSum (fun i ↦ D.a i * D.d i x * L (mean R D dk i (D.v i)))
      (∫ k, W k k x L ∂dk) := by
  have hs := integrate_kernel R D dk h L (continuous_const (y := x)) continuous_id
  simp only [id_eq] at hs
  convert hs using 1
  funext i
  simp only [coeff,mean_apply,integral_const_mul]

variable [IsTopologicalAddGroup Y]

theorem kernel_action (h : Expands R D W) (y : Y) (k : K) (L : E →L[ℂ] ℂ) :
    HasSum (fun i ↦ D.a i * compactDual R D dk i y * L (R.ev k (D.v i)))
      (∫ t, W k t (R.ev t y) L ∂dk) := by
  have he : Continuous (fun t ↦ R.ev t y) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  have hs := integrate_kernel R D dk h L he (continuous_const (y := k))
  convert hs using 1
  funext i
  change D.a i * D.d i (mean R D dk i y) * L (R.ev k (D.v i)) = _
  rw [mean_apply,← integral_const_mul,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by unfold coeff; ring)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
