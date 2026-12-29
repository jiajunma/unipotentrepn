import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.PBWPower

/-! # The one irreducible support input for JAMS Lemma 8.2 -/

noncomputable section
namespace BMSZ
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group G] {Q : ClassicalSpace V}

/-- Vogan, Theorem 8.4(c), in the form needed for the full classical
cover. There is no specified orbit. Find one supported point whose
full Jordan stratum has closure containing the annihilator variety.
The statement includes the component reduction of issue 151. -/
def AC.DenseWitness (s : Cover G Q) : Prop :=
  AC.ClassicalCover s →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : AC.HC s X), M.Irreducible →
    ∀ (F : Layers V X), AC.Good F M.K → (∀ u, F.act u = M.D (AC.HC.direction Q u)) →
    ∃ x ∈ AC.Symbols.support Q F.Gr, ∃ ys : DualPart, x ∈ shape Q ys ∧
      (AV.enveloping (AC.matrixLie Q)).av M.fibre ⊆ AC.tracePoint Q '' shapeClosure Q ys

/-- Registered only for the fixed compact cover. -/
class LocalAssumptions.DenseOrbit (s : Cover G Q) : Prop where
  witness : AC.DenseWitness s

end BMSZ
