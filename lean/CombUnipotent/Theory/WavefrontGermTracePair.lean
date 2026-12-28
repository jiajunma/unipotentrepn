import CombUnipotent.Theory.WavefrontGermCovectors

/-! # The two nuclear series have identical diagonal entries -/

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

theorem source_nuclear :
    Nuclear D.a (fun i ↦ mean R D dk i (D.v i)) D.d := by
  refine ⟨D.weights,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,h⟩ := mean_bound R D dk p hp
    obtain ⟨C,hC⟩ := D.vectors q hq
    exact ⟨dk.real Set.univ*C,fun i ↦ (h i (D.v i)).trans
      (mul_le_mul_of_nonneg_left (hC i) (measureReal_nonneg))⟩
  intro x
  obtain ⟨p,_,h⟩ := D.dual
  exact ⟨p x,fun i ↦ h i x⟩

variable [IsTopologicalAddGroup Y]

theorem target_nuclear : Nuclear D.a D.v (compactDual R D dk) := by
  refine ⟨D.weights,D.vectors,?_⟩
  intro y
  obtain ⟨p,hp,h⟩ := D.dual
  obtain ⟨q,_,hb⟩ := mean_bound R D dk p hp
  exact ⟨dk.real Set.univ * q y,fun i ↦ (h i _).trans (hb i y)⟩

theorem paired_diagonals :
    (∑' i, D.a i * compactDual R D dk i (D.v i)) =
      ∑' i, D.a i * D.d i (mean R D dk i (D.v i)) := rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
