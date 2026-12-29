import CombUnipotent.Theory.GoodIntegralActualEmpty
import CombUnipotent.Theory.GoodIntegralActualRecovered

/-! # One domain for the geometric and transfer inputs of the fixed plan -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open SiegelRegistered (trim endpoint)
open SiegelCriterion (empty)
variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

/-- Add precisely the marked induction frames and the single parabolic
problem per available row. No Siegel decomposition enters this list. -/
def combined : LocalData :=
  let g := selected b hAtlas t h F f c
  let d := empty (scope b hAtlas t h F)
  { d with
    inductionFrames := fun S ↦ d.inductionFrames S ∪ g.inductionFrames S
    parabolics := d.parabolics ∪ g.parabolics }

theorem no_decompositions : (combined b hAtlas t h F f c).siegel = ∅ := rfl

variable [w : LocalAssumptions (combined b hAtlas t h F f c)]

include w in
theorem for_scope : LocalAssumptions (empty (scope b hAtlas t h F)) where
  __ := w
  normalizedCenter r a := w.normalizedCenter r (Or.inl a)
  inducedSupport r a := w.inducedSupport r (Or.inl a)
  schmidVilonen r a := w.schmidVilonen r (Or.inl a)
  wavefrontInduction r a := w.wavefrontInduction r (Or.inl a)

include w in
theorem for_geometry : LocalAssumptions (selected b hAtlas t h F f c) where
  __ := vacant
  normalizedCenter r a := w.normalizedCenter r (Or.inr a)
  inducedSupport r a := w.inducedSupport r (Or.inr a)
  schmidVilonen r a := w.schmidVilonen r (Or.inr a)
  wavefrontInduction r a := w.wavefrontInduction r (Or.inr a)

end BMSZ.Theory.GoodIntegral.Actual
