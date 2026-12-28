import CombUnipotent.Theory.GoodIntegralActualDistribution
import CombUnipotent.Theory.GoodIntegralActualSources

/-! # One list of local geometric problems per flag and no assumed decomposition -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

open SiegelRegistered (trim endpoint)
open SiegelCriterion (empty)
variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (empty (scope b t h F))]

theorem Criteria.from_sources (a : Criteria F)
    (l : ∀ i, LeviSources (base b t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i, SupportSources (base b t h F i) (F i).u) :
    let _ := a.assumptions b t h F
    Result b t h F (Comparisons.of_sources b t h F (a.compact b F) l s) := by
  let _ := a.assumptions b t h F
  exact result b t h F _

theorem Criteria.from_family (a : Criteria F)
    (l : ∀ i, RegisteredFamily (base b t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail)) :
    let _ := a.assumptions b t h F
    Result b t h F (Comparisons.of_family b t h F (a.compact b F) l) := by
  let _ := a.assumptions b t h F
  exact result b t h F _

end BMSZ.Theory.GoodIntegral.Actual
