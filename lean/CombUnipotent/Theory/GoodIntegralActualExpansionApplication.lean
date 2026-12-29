import CombUnipotent.Theory.GoodIntegralActualExpansion
import CombUnipotent.Theory.GoodIntegralActualTransitions

/-! # Application at one orbit from group characters and compact transitions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
    (r : FactorModels (ordinaryList b t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_expansions [a : LocalAssumptions (expansionList b t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := expansion_recover b t h c w r a)) :
    Application b t h c hz d (localProof := expansion_recover b t h c w r a) :=
  theorem_2_1_at b t h c hz d (localProof := expansion_recover b t h c w r a)

theorem expansion_support {P : ClassicalGroup.Family.SiegelProblem}
    (e : P ∈ (expansionList b t h c w r).scalarSeries) :
    P.s = .B ∨ (P.s = .D ∧ P.xs.sum ≠ 2) := by
  obtain ⟨_,hp⟩ := e
  exact orthogonal_only hp.2

/-- Only non-elementary orthogonal rows can require compact transitions. -/
theorem from_expansions (a : LocalAssumptions (omitLengths (expansionList b t h c w r)))
    (g : Edges (expansionList b t h c w r)) :
    LocalAssumptions (combinedList b t h c) :=
  expansion_recover b t h c w r (from_edges (E := expansionList b t h c w r) a g)

theorem theorem_2_1_at_expansion_transitions
    [a : LocalAssumptions (omitLengths (expansionList b t h c w r))]
    (g : Edges (expansionList b t h c w r)) (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := from_expansions b t h c w r a g)) :
    Application b t h c hz d (localProof := from_expansions b t h c w r a g) :=
  theorem_2_1_at_expansions b t h c w r hz d (a := from_edges (E := expansionList b t h c w r) a g)

theorem theorem_2_1_mixed_expansion_transitions
    [a : LocalAssumptions (omitLengths (expansionList b t h c w r))]
    (g : Edges (expansionList b t h c w r)) :
    MixedRows.Conclusion b t h c (z := from_expansions b t h c w r a g) :=
  MixedRows.theorem_2_1_mixed b t h c (z := from_expansions b t h c w r a g)

end BMSZ.Theory.GoodIntegral.Actual
