import CombUnipotent.Theory.GoodIntegralActualTransfer

/-! # The joint domain demands exactly the two separate groups of theorems -/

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

theorem combined_iff :
    LocalAssumptions (combined b hAtlas t h F f c) ↔
      LocalAssumptions (empty (scope b hAtlas t h F)) ∧ LocalAssumptions (selected b hAtlas t h F f c) := by
  constructor
  · intro H
    exact ⟨for_scope b hAtlas t h F f c,for_geometry b hAtlas t h F f c⟩
  rintro ⟨a,d⟩
  refine {a with
    normalizedCenter := ?_
    inducedSupport := ?_
    schmidVilonen := ?_
    wavefrontInduction := ?_}
  · intro S r u
    exact Or.elim u (a.normalizedCenter r) (d.normalizedCenter r)
  · intro S r u
    exact Or.elim u (a.inducedSupport r) (d.inducedSupport r)
  · intro J u
    exact Or.elim u (a.schmidVilonen J) (d.schmidVilonen J)
  · intro J u
    exact Or.elim u (a.wavefrontInduction J) (d.wavefrontInduction J)

end BMSZ.Theory.GoodIntegral.Actual
