import CombUnipotent.Analysis.IntegralGradedAverages
import CombUnipotent.Analysis.SymplecticFullBlock
import CombUnipotent.Analysis.OpenCellClosureTensorConvergence
import CombUnipotent.Analysis.SchwartzComplete

/-! # Strong continuity and compact averages on the smaller full lifts -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology


variable {l n : ℕ} {G H D K : Type*}
  [Group G] [Group H] [Group D]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
  [TopologicalSpace K] [FirstCountableTopology K]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  (π : G →* (E →L[ℂ] E))
  (B : Oscillator (H × G) l) (C : Oscillator (D × H) n)

open SectionTen.Moment
attribute [local instance] Two.model_poly CompletedTensor.polynormable

theorem full_strong {i : K → H} (hi : Continuous i)
    (x : CompletedTensor E (Model l) ⧸ differences B π) :
    Continuous fun k ↦ full B π (i k) x := by
  obtain ⟨z,rfl⟩ := (differences B π).mkQ_surjective x
  have hc (y : Model l) : Continuous fun k ↦ (target B).act (i k) y :=
    (B.strong y).comp (hi.prodMk continuous_const)
  exact (differences B π).continuous_mkQ.comp
    (OpenCell.Closure.right_continuous (S := fun k ↦ (target B).act (i k)) hc z)

namespace Two

attribute [local instance] polynormable_quotient
  CompletedTensor.first_countable first_quotient

omit [PolynormableSpace ℂ E] in
theorem smaller_strong {i : K → D} (hi : Continuous i) (x : iteratedFull π B C) :
    Continuous fun k ↦ full C (full B π) (i k) x :=
  full_strong (full B π) C hi x

omit [PolynormableSpace ℂ E] in
theorem smaller_dual : SeparatingDual ℂ (iteratedFull π B C) :=
  separating_quotient (StarExact.relations_closed _)

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  [SecondCountableTopology K] {dk : Measure K} [IsFiniteMeasure dk]
  [FirstCountableTopology E]

theorem smaller_accepts {i : K → D} (hi : Continuous i) :
    Accepts dk i (full C (full B π)) {κ | Continuous κ} :=
  accepts_quotient (differences C (full B π)) (smaller_strong π B C hi)

end Two
end BMSZ.Analysis.Symplectic
