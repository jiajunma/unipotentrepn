import CombUnipotent.AC.DenseWitness
import CombUnipotent.Annihilator.CoordinateDimension

/-! # Three independent estimates for the irreducible support witness -/

noncomputable section
namespace BMSZ
open BMSZ.AC Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

/-- Issue 190. The full stratum need not be contained in the
annihilator variety of a single connected piece. -/
def AC.TopStratum (s : Cover G Q) : Prop :=
  ClassicalCover s →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.Irreducible →
    ∃ ys : DualPart, (shape Q ys).Nonempty ∧ M.bounded ys ∧
      AV.DualSpace.dim (tracePoint Q '' shape Q ys) ≤
        AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre)

/-- Issue 191. All good filtrations, with no requirement on length
or infinitesimal character. -/
def AC.SymbolGrowth (s : Cover G Q) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X) (F : Layers V X),
    Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
    AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre) ≤
      2 * AV.DualSpace.dim (tracePoint Q '' Symbols.support Q F.Gr)

/-- Issue 192. A nonempty part of the boundary on the noncompact
summand has strictly less than half the full dimension. -/
def AC.StrictBoundary (Q : ClassicalSpace V) : Prop :=
  ∀ (ys : DualPart), (shape Q ys).Nonempty →
  ∀ S : Set (Module.End ℂ V), S.Nonempty → S ⊆ Q.p →
    S ⊆ shapeClosure Q ys → Disjoint S (shape Q ys) →
    2 * AV.DualSpace.dim (tracePoint Q '' S) <
      AV.DualSpace.dim (tracePoint Q '' shape Q ys)

class LocalAssumptions.MaximalStratum (s : Cover G Q) : Prop where
  stratum : TopStratum s

class LocalAssumptions.GrowthOnSymbols (s : Cover G Q) : Prop where
  growth : SymbolGrowth s

class LocalAssumptions.CartanBoundary (Q : ClassicalSpace V) : Prop where
  strict : StrictBoundary Q

end BMSZ
