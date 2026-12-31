import CombUnipotent.Theory.GoodIntegralActualMoments
import CombUnipotent.Theory.GoodIntegralActualByGroup

/-! # Changing the registry of a doubled chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M)

section
variable (E : LocalData)
    (r : M.Registered) (u : LieModels b)
  (r' : M.Registered)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn E)]
  [hPrimitive : Fact (LocalData.PrimitiveOn E)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn E)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn E)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn E)]

/-- The charts depend on the models but do not depend on the registry
proofs on the real forms or on the smooth categories. -/
def on_registry (g : Groups b) (d : FixedData (change b E) r' (changed b E u))
    {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)
    (q : GoodParabolic.Chart E (M.tensors r.stable) (b.coordinates r g.pairs)
      ((Catalog.category r g.smooth).continuous_neg (Catalog.components r g.smooth))
      p hd .fixed) : d.siegel.parabolic.DoubledChart p hd := q

/-- The chosen history uses the same tensors after restriction of the list. -/
theorem on_registry_history (d : FixedData (change b E) r' (changed b E u))
    {xs : DualPart} (p : Paint xs) :
    (M.tensors r.stable).Earlier (b.charts r) b.stages p
      (d.siegel.parabolic.registered.plan.rep p) :=
  Tensors.earlier (D := GoodCharacter.expanded (GoodPrimitive.expanded E))
    (d.siegel.parabolic.registered.plan.history p)

end

end BMSZ.Theory.GoodIntegral.Actual
