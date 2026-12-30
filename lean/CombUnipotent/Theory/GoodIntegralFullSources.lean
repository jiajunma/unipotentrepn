import CombUnipotent.Theory.GoodIntegralFullAssembly

/-! # Only the residual flag needs a separate support computation -/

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
variable [LocalAssumptions (trim (scope b hAtlas t h F))]

omit [LocalAssumptions (core D)] in
set_option maxHeartbeats 2400000 in
/-- A support frame is used only in the residual quaternionic case. -/
theorem Assembly.of_characters
    (c : ∀ i, SiegelRegistered.endpoint (F i).problem →
      Nonempty (SiegelFourier.HC (F i).problem))
    (l : ∀ i, CharacterInputs (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) : Assembly b hAtlas t h F := by
  refine ⟨fun i e ↦ .inl (c i e),fun i ↦ ?_⟩
  let m := base b hAtlas t h F i
  let u := (F i).u
  let A := (forms b).stages.obj i.p.tail
  let a := (forms b).covers i.p.tail
  have e := (forms b).cycles i.p.tail
  have hv : GoodDirections.Full A.toClassicalGroup A.dirs :=
    (lie b t).velocities _ _ (parameter i.p.tail).valid
  have hc : GoodGrowth.CompactTopology A :=
    GoodSobolev.topology_of_globalization ((lie b t).velocities.painted i.p.tail)
      (LocalAssumptions.globalization (D := reduced (scope b hAtlas t h F)) A ⟨_,i.p.tail,rfl⟩)
  exact (l i).once m u a e hv hc (comparison b hAtlas t h F i (c i))
    (fun p ↦ (forms b).covers p) (s i)

set_option maxHeartbeats 2400000 in
theorem Assembly.of_sources
    (c : ∀ i, SiegelRegistered.endpoint (F i).problem →
      Nonempty (SiegelFourier.HC (F i).problem))
    (l : ∀ i, LeviSources (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) : Assembly b hAtlas t h F :=
  Assembly.of_characters b hAtlas t h F c
    (fun i ↦ (l i).characters _ _ _ _) s

end BMSZ.Theory.GoodIntegral.Actual
