import CombUnipotent.Theory.GoodIntegralFullResult

/-! # Direct rows need only a family of Levi characters -/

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

open SiegelRegistered (reduced trim)
variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (SiegelCriterion.empty (scope b hAtlas t h F))]

set_option maxHeartbeats 1500000 in
theorem Criteria.from_characters (a : Criteria F)
    (l : ∀ i, CharacterInputs (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) :
    let _ := a.assumptions b hAtlas t h F
    (Assembly.of_characters b hAtlas t h F (a.compact b F) l s).Conclusion b hAtlas t h F := by
  let _ := a.assumptions b hAtlas t h F
  exact Assembly.result b hAtlas t h F _

set_option maxHeartbeats 1500000 in
theorem Criteria.from_quotients (a : Criteria F)
    (l : ∀ i, LeviSources (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) :
    let _ := a.assumptions b hAtlas t h F
    (Assembly.of_sources b hAtlas t h F (a.compact b F) l s).Conclusion b hAtlas t h F := by
  let _ := a.assumptions b hAtlas t h F
  exact Assembly.result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
