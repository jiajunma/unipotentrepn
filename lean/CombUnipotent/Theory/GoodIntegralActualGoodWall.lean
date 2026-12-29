import CombUnipotent.Theory.GoodIntegralActualTransitions

/-! # The actual connected evaluation and restriction for a good parity parameter -/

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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

/-- Only the enveloping algebras of the supplied groups are needed. -/
inductive AlgebraAt : ∀ (R : Type) [Ring R] [Algebra ℂ R], Prop where
  | group (s z) (v : Parameter.Valid s z) : AlgebraAt (b s z v).R

def basic : LocalData where
  enveloping := AlgebraAt b

def plain : Catalog (basic b) M :=
  change b (E := basic b) (fun s z v ↦ AlgebraAt.group s z v)

/-- The evaluation map has the actual representatives as coordinates.
In the index two case these are coordinates on the connected group. -/
inductive BoundaryData (k : Parameter) (U : Type) : Type 1 where
  | connected (one : twists k.xs k.s = 1) (eval : Evaluation k U)
  | orthogonal (many : twists k.xs k.s ≠ 1) (V : Type)
      (restriction : Restriction U V) (eval : Evaluation k V)

namespace BoundaryData
variable {k : Parameter} {U : Type} (g : BoundaryData k U)

def packet : Packet := by
  cases g with
  | connected _ e | orthogonal _ _ _ e => exact e.packet

def indexTwo : Set IndexTwo := by
  cases g with
  | connected _ _ => exact ∅
  | orthogonal _ _ r _ => exact {r.model}

theorem problems (E : LocalData) (hp : g.packet ∈ E.packets)
    (hr : g.indexTwo ⊆ E.restrictions) : GoodParameter.Problems E k U := by
  unfold GoodParameter.Problems
  cases g with
  | connected h e =>
    rw [ite_eq_left h]
    exact ⟨e,hp⟩
  | orthogonal h V r e =>
    rw [ite_eq_right h]
    exact ⟨V,r,e,hr rfl,hp⟩

end BoundaryData

variable (k : Parameter)

/-- Fix the geometric cut and give the ordinary translation problem.
No assertion about the outcome of translation is part of these data. -/
structure WallData [LocalAssumptions (core (plain b))] where
  cut : TwoSidedIdeal ((forms (plain b)).stage k).R → Prop
  geometry : (forms (plain b)).Geometry (registered (plain b) hAtlas) k cut
  evaluation : BoundaryData k ((forms (plain b)).Point (registered (plain b) hAtlas) k cut)

abbrev WallAt := ∀ [LocalAssumptions (core (plain b))], WallData b hAtlas k

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
