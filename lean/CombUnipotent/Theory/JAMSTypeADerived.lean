import CombUnipotent.Theory.JAMSTypeAExtension
import CombUnipotent.Theory.JAMSUnitVelocities
import CombUnipotent.Theory.JAMSUnitaryReindex
import CombUnipotent.Theory.JAMSUnitaryProjection

/-! # The differentiated action chosen by the unique type A path test -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator
open scoped ContDiff

/-- The operator selected by the path test. At each of the four matrix
models the existence and uniqueness proof is supplied by that model. -/
def typeADerived {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    {m : G → Mat n} {X : Action G}
    (F : ∀ _ : SmoothA X, ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V,
      Differentiates m X D) (h : SmoothA X) :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V :=
  (F h).exists.choose

end BMSZ.Theory.Paper.JAMS.Family
