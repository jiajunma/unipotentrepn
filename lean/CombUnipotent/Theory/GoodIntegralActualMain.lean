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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open SiegelEndpoint (endpoint)
variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
variable [LocalAssumptions (scope b hAtlas t h F)]

theorem Criteria.from_sources
    (l : ∀ i, LeviSources (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i, SupportSources (base b hAtlas t h F i) (F i).u) :
    Result b hAtlas t h F (Comparisons.of_sources b hAtlas t h F l s) := by
  exact result b hAtlas t h F _

theorem Criteria.from_family
    (l : ∀ i, RegisteredFamily (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail)) :
    Result b hAtlas t h F (Comparisons.of_family b hAtlas t h F l) := by
  exact result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
