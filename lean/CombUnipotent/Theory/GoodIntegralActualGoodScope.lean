import CombUnipotent.Theory.GoodIntegralActualGoodList

/-! # No extra induction, comparison or counting inputs for the good packet -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- The initial hypotheses specify Duflo, finite length on the atlas,
and Howe bilinear duality and closure on the admissible pairs. -/
theorem basic_iff :
    LocalAssumptions (core (plain b)) ↔
      (∀ s z v, TypeAPacket.Duflo (b s z v).R) ∧
      (∀ s z, (category (M.atlas s z)).FiniteLength) ∧
      (∀ s z u, Parameter.Valid s z → Parameter.Valid (Kind.dual s) u →
        let p := (OscillatorChoice.models b).dualPair s z u
        p.Howe ∧ p.Closed) := by
  constructor
  · intro a
    refine ⟨fun s z v ↦ a.duflo _ (AlgebraAt.group s z v),
      fun s z ↦ a.smoothFinite _ ⟨s,z,rfl⟩,?_⟩
    intro s z u hs hu
    have hp : (OscillatorChoice.models b).dualPair s z u ∈ (core (plain b)).howePairs :=
      ⟨s,z,u,⟨hs,hu⟩,rfl⟩
    exact ⟨a.howeBilinear _ hp,a.howeClosure _ hp⟩
  rintro ⟨u,f,p⟩
  refine {vacant with duflo := ?_,smoothFinite := ?_,howeBilinear := ?_,howeClosure := ?_}
  · intro R _ _ hR
    cases hR with
    | group s z v => exact u s z v
  · rintro _ ⟨s,z,v,⟨h₁,h₂⟩,rfl⟩
    exact (p s z v h₁ h₂).1
  · rintro _ ⟨s,z,v,⟨h₁,h₂⟩,rfl⟩
    exact (p s z v h₁ h₂).2
  · rintro _ ⟨s,z,rfl⟩
    exact f s z

variable (k : Parameter) (w : WallAt b k)

/-- Restriction to the one wall preserves the group and Lie model. -/
def differential (t : LieModels b) : LieModels (onWall b k w) :=
  fun s z v ↦ {t s z v with iso := (t s z v).iso}

theorem weak (h : ∀ s z v, WeakCategory (b s z v)) :
    ∀ s z v, WeakCategory (onWall b k w s z v) := by
  intro s z v
  obtain ⟨a,c,e,f,g,l,u⟩ := h s z v
  exact ⟨a,c,e,f,g,l,u⟩

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

abbrev Cycles := CycleDataAt (onWall b k w) (differential b k w t) (weak b k w h)

variable (c : Cycles b k w t h)

def inputs := combinedList (onWall b k w) (differential b k w t) (weak b k w h) c

theorem domains :
    (inputs b k w t h c).siegel = ∅ ∧
    (inputs b k w t h c).parabolics = ∅ ∧
    (∀ S, (inputs b k w t h c).inductionFrames S = ∅) ∧
    (inputs b k w t h c).packets = (wallList b k w).packets ∧
    (inputs b k w t h c).restrictions = (wallList b k w).restrictions :=
  ⟨rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
