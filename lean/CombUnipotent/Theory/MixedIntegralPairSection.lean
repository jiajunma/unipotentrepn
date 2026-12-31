import CombUnipotent.Theory.MixedIntegralPairScalar
import CombUnipotent.Theory.MixedIntegralAction
import CombUnipotent.Theory.MixedIntegralSampling

/-! # The inner evaluation on the original ordinary or covering section -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

open MeasureTheory MixedIntegral
open scoped InnerProductSpace
namespace MixedParameter.Direct

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p) (v : b.Realized r)

variable (x : Paints k) {Y : Action (M.G k.s k.z)}
  (e : Action.Match Y (H.target v x))
  (D₀ : MixedIntegral.Metric (LeviAction (p := p) v x.2))

/-- Apply the scalar compact picture to the first tensor factor.
The evaluation has values in the Hilbert space of the residual lift. -/
def pairedSection (z : Y.V)
    (u : Flag.compactGroup (position b r f k) × Segment.K L.quaternionic L.rows) :
    D₀.hilbert.E :=
  (d.scalar (H.display v x).1).residual D₀
    (H.models.values (H.display v x) (e.f z) u.1) u.2

theorem continuous_pairedSection (z : Y.V) : Continuous (H.pairedSection v x e D₀ z) :=
  (((d.scalar (H.display v x).1).residual D₀).continuous.comp
    ((H.models.continuous_values (H.display v x) (e.f z)).comp continuous_fst)).eval
      continuous_snd

def pairedCoefficient (z t : Y.V)
    (u : Flag.compactGroup (position b r f k) × Segment.K L.quaternionic L.rows) : ℂ :=
  ⟪H.pairedSection v x e D₀ t u,H.pairedSection v x e D₀ z u⟫_ℂ

theorem continuous_paired (z t : Y.V) : Continuous (H.pairedCoefficient v x e D₀ z t) :=
  (H.continuous_pairedSection v x e D₀ t).inner (H.continuous_pairedSection v x e D₀ z)

theorem first_integral (z t : Y.V) (g : Flag.compactGroup (position b r f k)) :
    H.integrand v x e D₀ z t g =
      ∫ j, H.pairedCoefficient v x e D₀ z t (g,j) ∂Measure.haar :=
  (d.scalar (H.display v x).1).pair_integral D₀ _ _

end MixedParameter.Direct
end BMSZ.Theory
