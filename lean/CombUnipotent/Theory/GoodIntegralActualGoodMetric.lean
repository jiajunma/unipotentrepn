import CombUnipotent.Theory.GoodIntegralActualGoodList

/-! # The actual positive form on each good parity class -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M)

open GoodSiegel _root_.ACResult

variable {b} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {r : M.Registered}
  (d : GoodSiegel.Data b r)
    (k : Parameter)

/-- The index set is obtained by the Pieri calculation. -/
abbrev IndexAt := Pieri.Indices k.orbit.dualOrbit k.z .I × Fin (twists (good k.xs k.s) k.s)

def painting (i : IndexAt k) : Labels k.xs k.s k.z :=
  no_bad _ k.orbit k.z (fromPieri k.orbit.dualOrbit k.z i)

/-- A witness for the integral on the original action. The metric,
the associated cycle and all measured estimates use its own plan. -/
def Realizes (i : IndexAt k) (Y : Action (M.G k.s k.z)) : Prop :=
  let j := painting k i
  ∃ W : GoodIntegral.Actual (b.position k r) k.orbit j (label k d.parabolic j) Y,
    W.plan = d.parabolic.registered.plan ∧ Computed W ∧
    MeasuredSteps W.plan ∧
    (∀ l : Index W.plan.toStages, ∀ f : Flag l, MeasuredFlag W.plan l f) ∧
    d.IntegralCycles W.plan ∧ d.parabolic.VerifiedCycles k W

theorem realizes_iff (p : b.Wall r k) (i : IndexAt k) (Y : Action (M.G k.s k.z)) :
    Realizes d k i Y ↔
      IntegralAt (GoodSiegel.Row.good (m := d) k p) d.parabolic.registered.plan
        (fromPieri k.orbit.dualOrbit k.z i) Y := by
  constructor
  · rintro ⟨W,e,_,_,_,h,v⟩
    exact ⟨W,e,h,v⟩
  rintro ⟨W,e,h,v⟩
  exact ⟨W,e,W.computed,measured_steps W.plan,measured_flag W.plan,h,v⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
