import CombUnipotent.Theory.MixedIntegralPairSection
import CombUnipotent.Theory.MixedParameterLinearGroup

/-! # Absolute convergence and both orders of integration in the mixed compact picture -/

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

theorem integrable_pair (z t : Y.V) :
    Integrable (H.pairedCoefficient v x e D₀ z t) (Measure.haar.prod Measure.haar) := by
  let : SecondCountableTopology (Segment.K L.quaternionic L.rows) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (H.continuous_paired v x e D₀ z t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem double_pair (z t : Y.V) :
    (∫ g, H.integrand v x e D₀ z t g ∂Measure.haar) =
      ∫ u, H.pairedCoefficient v x e D₀ z t u ∂(Measure.haar.prod Measure.haar) := by
  rw [integral_prod _ (H.integrable_pair v x e D₀ z t)]
  exact integral_congr_ae (Filter.Eventually.of_forall (H.first_integral v x e D₀ z t))

theorem reverse_pair (z t : Y.V) :
    (∫ g, H.integrand v x e D₀ z t g ∂Measure.haar) =
      ∫ j, ∫ g, H.pairedCoefficient v x e D₀ z t (g,j) ∂Measure.haar ∂Measure.haar :=
  (H.double_pair v x e D₀ z t).trans
    (integral_prod_symm _ (H.integrable_pair v x e D₀ z t))

theorem each_pair (z t : Y.V) (j : Segment.K L.quaternionic L.rows) :
    Integrable (fun g ↦ H.pairedCoefficient v x e D₀ z t (g,j)) Measure.haar :=
  ((H.continuous_paired v x e D₀ z t).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end MixedParameter.Direct
end BMSZ.Theory
