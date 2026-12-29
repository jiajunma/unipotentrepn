import CombUnipotent.Theory.GoodIntegralActualTestHaar
import CombUnipotent.Theory.GoodIntegralActualUnion

/-! # The actual flag and its upper integrals on the plan of Theorem 2.1 -/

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

open OscillatorChoice OscillatorChoice.SignatureData
variable [LocalAssumptions (core D)] (w : Tests b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (f : FrameChoices b hAtlas t h (standard b w)) (c : CharacterCycles b hAtlas t h (standard b w))

variable [LocalAssumptions (combined b hAtlas t h (standard b w) f c)]

theorem tested (a : Criteria (standard b w)) :
    let F := standard b w
    let _ := for_scope b hAtlas t h F f c
    let _ := for_geometry b hAtlas t h F f c
    let _ := a.assumptions b hAtlas t h F
    (∀ (i : Index (forms b).stages) (k : Source (program (forms b).stages i.p i.hd)),
      let P := program (forms b).stages i.p i.hd
      let Z := (F i).a.Z.family
      OscillatorChoice.Rallis.Conclusion (Z.d k).ambient ∧
      ∀ x, 0 < (SiegelVacuum.average (Z.d k) (SiegelVacuum.upper P.setup k Z) x (bar x)).re ↔
        x ∉ relations (Symplectic.source (Z.d k).ambient)) ∧
    Result b hAtlas t h F (Comparisons.of_selected b hAtlas t h F f c (a.compact b F)) := by
  exact ⟨fun i k ↦ ⟨test_upper b w i k,test_strict b w i k⟩,
    a.on_selected b hAtlas t h (standard b w) f c⟩

end BMSZ.Theory.GoodIntegral.Actual
