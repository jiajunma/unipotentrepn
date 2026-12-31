import CombUnipotent.Theory.BadGroupOrbit

/-! # Recover the entire upper bound of Counting Proposition 9.3 from the connected packet -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands.BadGroup
variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))

theorem paintings :
    Counting.count (rows xs s) (kind s) (sign xs s) .I =
      Nat.card (Bad.Paint (badDiagram h) s) :=
  BadFactor.count h

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {U : Type} {j : Branch}

theorem upper (hc : Connected D U (rows xs s) (kind s) (sign xs s) j) :
    Nat.card U ≤ Nat.card (Bad.Paint (badDiagram h) s) := by
  rw [hc.count]
  cases j with
  | I => exact (paintings h).le
  | II =>
    rw [BadFactor.other h]
    split <;> simp

end Langlands.BadGroup

end BMSZ.Theory
