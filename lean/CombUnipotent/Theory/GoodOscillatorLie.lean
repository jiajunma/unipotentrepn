import CombUnipotent.Theory.GoodOscillatorEnveloping

/-! # From weak actions of a classical group to its actual complex enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} (a : S.CoverData)
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    {π : S.G →* (E →L[ℂ] E)}

namespace WeakAction

variable (h : WeakAction π)

def lie : realLie a →ₗ⁅ℝ⁆ Module.End ℂ E where
  toFun X := (operator a h X).toLinearMap
  map_add' x y := congrArg ContinuousLinearMap.toLinearMap (map_add (differential a h) x y)
  map_smul' r x := congrArg ContinuousLinearMap.toLinearMap (map_smul (differential a h) r x)
  map_lie' {x y} := LinearMap.ext (bracket a h x y)

def enveloping : Envelope (realLie a) →ₐ[ℂ] Module.End ℂ E :=
  extend (lie a h)

theorem generator_test (X : realLie a) (u : E) (L : E →L[ℂ] ℂ) {d : ℝ → S.G}
    (hd : Direction d) (hx : HasDerivAt (S.native.represent ∘ d) X.val 0) :
    HasDerivAt (fun t ↦ L (π (d t) u))
      (L (enveloping a h (inclusion (realLie a) X) u)) 0 := by
  rw [enveloping,extend_inclusion]
  exact along_test a h u L hd hx

end WeakAction

end BMSZ.Theory.GoodOscillator
