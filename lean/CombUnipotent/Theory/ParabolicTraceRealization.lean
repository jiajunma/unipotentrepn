import CombUnipotent.Theory.ParabolicTraceFormula

/-! # Realizations indexed by the original group and induction data -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  {p : Parabolic M G}

open Column

/-- Choose the geometry and the section models only for registered pairs.
This structure has no fields asserting an identity of distributions. -/
inductive Realization (p : Parabolic M G) : Type 1 where
  | mk [TopologicalSpace M] [MeasurableSpace M] [IsTopologicalGroup M]
      [T2Space M] [BorelSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
      [T2Space G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
      (c : Chart p) (m : MatrixTests p.target)
      (models : ∀ X Y, (X,Y) ∈ p.models → SmoothPair c X Y)

def Realization.characters (r : Realization p) : Set CharacterModel := by
  cases r with
  | mk c _ _ => exact c.characters

theorem Realization.formula (r : Realization p)
    (h : ∀ Q ∈ r.characters, Q.Valid) : p.Formula := by
  cases r with
  | mk c m models => exact c.formula m models h

end BMSZ.Theory.CharacterSpace.Parabolic
