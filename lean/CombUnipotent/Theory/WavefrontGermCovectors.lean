import CombUnipotent.Theory.WavefrontGermMean

/-! # Continuous covectors on the compact picture -/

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

omit [CompleteSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [FirstCountableTopology E] [SecondCountableTopology K] in
theorem scalar_integrable (i : ℕ) (y : Y) (L : E →L[ℂ] ℂ) :
    Integrable (fun k ↦ D.b i k * L (R.ev k y)) dk := by
  have he : Continuous (fun k ↦ R.ev k y) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  exact ((D.profile i).mul (L.continuous.comp he)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def covector (i : ℕ) : Y →ₗ[ℂ] ℂ where
  toFun y := D.d i (mean R D dk i y)
  map_add' y z := by
    simp only [mean_apply,map_add,mul_add]
    exact integral_add (scalar_integrable R D dk i y _) (scalar_integrable R D dk i z _)
  map_smul' a y := by
    simp only [mean_apply,map_smul,smul_eq_mul,RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

variable [IsTopologicalAddGroup Y]

def compactDual (i : ℕ) : Y →L[ℂ] ℂ where
  toLinearMap := covector R D dk i
  cont := by
    obtain ⟨q,hq,h⟩ := mean_bound R D dk (testNorm (D.d i)) (testNorm_continuous _)
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have ht : Continuous (fun z ↦ dk.real Set.univ * q (z-y)) :=
      continuous_const.mul (hq.comp (continuous_id.sub continuous_const))
    filter_upwards [ht.continuousAt.eventually
      (gt_mem_nhds (show dk.real Set.univ * q (y-y) < ε by simpa using hε))] with z hz
    change dist (covector R D dk i z) (covector R D dk i y) < ε
    rw [dist_eq_norm,← map_sub]
    exact (h i (z-y)).trans_lt hz

end BMSZ.Theory.WavefrontRow.Incidence.Germs
