import CombUnipotent.Symmetric.MarkedLengthOrbit
import CombUnipotent.Symmetric.MarkedLengthChain

/-! # A maximal finite subrepresentation contains every compact finite vector -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.InductionStep
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)

/-- This is the maximal subspace argument on the original topological action. -/
theorem maximal_finite_invariant (ha : ACC (operators X)) :
    ∃ M : Invariant (operators X), FiniteDimensional ℂ M.val ∧
      ∀ N : Invariant (operators X), FiniteDimensional ℂ N.val → N ≤ M := by
  let Z : Invariant (operators X) := ⟨⊥, Submodule.isClosed_of_finiteDimensional _, by
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]⟩
  obtain ⟨M, hm, hmax⟩ :=
    maximal_finite X (fun N : Invariant (operators X) ↦ N.val) ha Z rfl
  refine ⟨M, hm, ?_⟩
  intro N hn
  apply le_of_maximal_finite X M.val N.val (stable_sup X M.val N.val M.prop.2 N.prop.2)
  intro T hT hs hfin
  exact hmax ⟨T, hT, hs⟩ hfin

variable [SecondCountableTopology K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
  (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)

include dk hv hc in
/-- The algebraic sum of the finite orbit spans is contained in one
finite-dimensional closed subspace, hence equals the entire space by density. -/
theorem finite_of_acc (hz : ∀ g k, Commute g (i k)) (ha : Admissible dk i (operators X))
    (hacc : ACC (operators X)) : FiniteDimensional ℂ X.V := by
  obtain ⟨M, hm, hmax⟩ := maximal_finite_invariant X hacc
  have htop : InductionStep.whole (operators X) ≤ M := by
    apply le_of_compact_finite i X dk hv hc
    intro x _ hf
    let N := Submodule.span ℂ (Set.range fun g ↦ X.act g x)
    have hn : FiniteDimensional ℂ N := finite_orbit_of_compact i X dk hz hc ha hf
    exact hmax ⟨N, N.isClosed_of_finiteDimensional, actionSpan_stable X x⟩ hn (mem_actionSpan X x)
  exact finite_of_total X M.val (fun x ↦ htop (show x ∈ (InductionStep.whole (operators X)).val from trivial))

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
