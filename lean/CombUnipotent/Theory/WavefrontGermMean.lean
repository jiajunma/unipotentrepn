import CombUnipotent.Theory.WavefrontGermNuclear

/-! # Weighted compact evaluations as actual Fréchet integrals -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

structure Evaluations (K E Y : Type) [TopologicalSpace K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] where
  ev : K → Y →L[ℂ] E
  joint : Continuous (fun z : Y × K ↦ ev z.2 z.1)
  separate : ∀ y, (∀ k, ev k y = 0) → y = 0

variable {K E Y : Type} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (R : Evaluations K E Y) (D : KernelSeries K E Y)
variable [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk]

omit [CompleteSpace E] in
theorem compact_summable (i : ℕ) (y : Y) :
    SummableIn dk (fun k ↦ D.b i k • R.ev k y) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have he : Continuous (fun k ↦ R.ev k y) :=
    R.joint.comp (continuous_const.prodMk continuous_id)
  exact .of_compact ((D.profile i).smul he) (.of_compactSpace _)

def mean (i : ℕ) (y : Y) : E := (compact_summable R D dk i y).integral

theorem mean_apply (i : ℕ) (y : Y) (L : E →L[ℂ] ℂ) :
    L (mean R D dk i y) = ∫ k, D.b i k * L (R.ev k y) ∂dk := by
  have h := ((compact_summable R D dk i y).represents L).2
  simpa only [mean,map_smul,smul_eq_mul] using h

theorem mean_bound (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ q : Seminorm ℂ Y, Continuous q ∧
      ∀ i y, p (mean R D dk i y) ≤ dk.real Set.univ * q y := by
  obtain ⟨q,hq,h⟩ := compact_family R.ev R.joint hp
  refine ⟨q,hq,?_⟩
  intro i y
  have s := compact_summable R D dk i y
  apply le_trans (s.integral_le hp)
  have h' (k) : p (D.b i k • R.ev k y) ≤ q y := by
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p _) (D.unit i k)).trans (h k y)
  simpa only [integral_const,smul_eq_mul] using
    integral_mono (s.bound p hp) (integrable_const (q y)) h'

end BMSZ.Theory.WavefrontRow.Incidence.Germs
