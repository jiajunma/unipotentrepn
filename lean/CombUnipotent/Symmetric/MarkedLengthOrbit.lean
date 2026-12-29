import CombUnipotent.Symmetric.MarkedLengthSpans
import CombUnipotent.Symmetric.MarkedLengthMaximum
import CombUnipotent.Symmetric.MarkedCentralAverage
import CombUnipotent.Analysis.QuotientDualReproduce

/-! # Reproduction of a compact finite vector with the inverse-orbit convention -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)

def inverseInclusion (hz : ∀ g k, Commute g (i k)) : K →* G where
  toFun k := (i k)⁻¹
  map_one' := by rw [map_one, inv_one]
  map_mul' := inv_mul_of_central i hz

theorem inverse_finite (hz : ∀ g k, Commute g (i k)) {x : X.V}
    (hf : FiniteOrbit i (operators X) x) :
    FiniteOrbit (inverseInclusion i hz) (operators X) x := by
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k ↦ X.act (i k)⁻¹ x))
  rw [inv_range i X x]
  exact hf

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [PolynormableSpace ℂ X.V]

/-- Only finite rank of the averaging operators and continuity of the inverse
compact orbits enter the full orbit bound. No simplicity is needed. -/
theorem finite_orbit_of_compact (hz : ∀ g k, Commute g (i k))
    (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x) (ha : Admissible dk i (operators X))
    {x : X.V} (hf : FiniteOrbit i (operators X) x) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g ↦ X.act g x)) := by
  obtain ⟨κ, hk, ht, he⟩ :=
    finite_reproduced dk (inverseInclusion i hz) (operators X) x (hc x) (inverse_finite i X hz hf)
  exact finite_average_orbit i X dk hz ha hk ht (x := x) (y := x) he

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
