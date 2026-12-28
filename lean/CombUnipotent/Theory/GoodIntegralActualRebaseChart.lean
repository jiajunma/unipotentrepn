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

variable {D : LocalData} {M : Models} (b : Catalog D M)

section
variable {E : LocalData} (env : ∀ s z v, E.enveloping (b s z v).R)
  [LocalAssumptions D] [LocalAssumptions E] (r : M.Registered D) (u : LieModels b)
  (r' : M.Registered E)

/-- The charts depend on the models but do not depend on the registry
proofs on the real forms or on the smooth categories. -/
def on_registry (g : Groups b) (d : FixedData (change b env) r' (changed b env u))
    {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)
    (q : GoodParabolic.Chart E (M.tensors r.stable) (b.coordinates r g.pairs)
      ((Catalog.category r g.smooth).continuous_neg (Catalog.components r g.smooth))
      p hd .fixed) : d.siegel.parabolic.DoubledChart p hd := q

/-- The chosen history uses the same tensors after restriction of the list. -/
theorem on_registry_history (d : FixedData (change b env) r' (changed b env u))
    {xs : DualPart} (p : Paint xs) :
    (M.tensors r.stable).Earlier (b.charts r) b.stages p
      (d.siegel.parabolic.registered.plan.rep p) :=
  Tensors.earlier (D := verified (GoodCharacter.expanded (GoodPrimitive.expanded E)))
    (d.siegel.parabolic.registered.plan.history p)

end

end BMSZ.Theory.GoodIntegral.Actual
