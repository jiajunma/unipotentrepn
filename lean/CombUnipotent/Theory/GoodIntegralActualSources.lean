import CombUnipotent.Theory.GoodIntegralActualFixed
import CombUnipotent.Theory.GoodIntegralFamilySources

/-! # A single registered family and independently chosen support frames -/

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
variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- The Siegel reduction keeps the two geometric lists of the initial
scope. The corresponding membership tests need no new registrations. -/
theorem source_lists :
    (reduced (scope b hAtlas t h F)).parabolics = D.parabolics ∧
    (reduced (scope b hAtlas t h F)).inductionFrames = D.inductionFrames :=
  ⟨rfl,rfl⟩

attribute [local instance] SiegelRegistered.assumptions
variable [LocalAssumptions (trim (scope b hAtlas t h F))]

set_option maxHeartbeats 600000 in
/-- The character family and the support calculation can use
independent predecessors. Neither requires a result at the new row. -/
theorem Comparisons.of_sources
    (c : ∀ i, SiegelRegistered.endpoint (F i).problem →
      Nonempty (SiegelFourier.HC (F i).problem))
    (l : ∀ i, LeviSources (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i, SupportSources (base b hAtlas t h F i) (F i).u) : Comparisons b hAtlas t h F := by
  refine ⟨c,fun i ↦ ?_⟩
  exact InducedInputs.of_sources (base b hAtlas t h F i) (F i).u
    ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)
    (fun p ↦ (forms b).covers p) (l i) (s i)

set_option maxHeartbeats 600000 in
/-- If the matrix estimates are already proved, only the selected
family of normalized inductions needs to be registered. -/
theorem Comparisons.of_family
    (c : ∀ i, SiegelRegistered.endpoint (F i).problem →
      Nonempty (SiegelFourier.HC (F i).problem))
    (l : ∀ i, RegisteredFamily (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail)) : Comparisons b hAtlas t h F := by
  refine ⟨c,fun i ↦ ?_⟩
  exact InducedInputs.of_family (base b hAtlas t h F i) (F i).u
    ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail) (l i)

end BMSZ.Theory.GoodIntegral.Actual
