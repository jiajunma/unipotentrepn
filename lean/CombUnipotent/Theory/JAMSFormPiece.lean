import CombUnipotent.Theory.JAMSClassicalFiniteDimension
import CombUnipotent.Theory.JAMSPrincipalUnitary
import CombUnipotent.Theory.JAMSClassicalNormRigidity
import CombUnipotent.Theory.JAMSReflectedNonnegative
import CombUnipotent.Theory.JAMSFormAction

/-! # Finite Lie subspaces on the original classical actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Theory.Paper.JAMS BMSZ.Theory.UnitaryLift
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A nonzero finite-dimensional complex subspace stable under every Lie direction.
The ambient representation can be infinite dimensional. -/
def FormFinitePiece {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : f.U n →ₐ[ℂ] Module.End ℂ V) : Prop :=
  ∃ S : Submodule ℂ V, S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧
    ∀ x : f.Lie n, ∀ v ∈ S, d (ι ℂ x) v ∈ S

/-- A finite Lie subspace for one of the actual adapted derivatives in (2.2).
The ambient action and its dual partition remain fixed. -/
def ClassicalFinitePiece (s : Signature) (xs : DualPart) (X : Action (standardGroup s).G) : Prop :=
  ∃ (b : BasisAt s) (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V),
    Adapted b ∧ Differentiates (classicalMatrix b) X d ∧
    Killed (Neutral.values xs) d ∧ FormFinitePiece d

end BMSZ.Theory.Paper.JAMS.Family
