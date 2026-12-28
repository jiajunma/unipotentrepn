import CombUnipotent.Theory.ParabolicTraceUnique
import CombUnipotent.Theory.ParabolicTraceRealization

/-! # Realizing all registered comparisons with the normalized measures -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  {p : Parabolic M G}

open Column

/-- All geometry comes from ordinary group factorizations. The models
use the unique Levi measure determined by the three given measures. -/
inductive FactorModel (p : Parabolic M G) : Type 1 where
  | mk [TopologicalSpace M] [MeasurableSpace M] [IsTopologicalGroup M]
      [T2Space M] [BorelSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
      [T2Space G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
      (d : Factors p) (m : MatrixTests p.target)
      (models : ∀ X Y, (X,Y) ∈ p.models → SmoothPair d.chart X Y)

def FactorModel.realization (d : FactorModel p) : Realization p := by
  cases d with
  | mk e m y => exact .mk e.chart m y

theorem FactorModel.formula (d : FactorModel p)
    (h : ∀ Q ∈ d.realization.characters, Q.Valid) : p.Formula :=
  d.realization.formula h

end BMSZ.Theory.CharacterSpace.Parabolic
