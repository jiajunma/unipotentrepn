import CombUnipotent.Theory.MixedIntegralDisplay

/-! # Pull back the given compact integral to the original ambient representation -/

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

open MeasureTheory
namespace MixedParameter.Direct

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p) (v : b.Realized r)

abbrev linearMetric (x : Paints k) := (d.scalar (H.display v x).1).metric

abbrev target (x : Paints k) := H.action (H.pair v x)

abbrev LeviAction (i : Smaller k) :=
  M.rep k.s (reduced k.xs k.s k.z) (v.label (reducedParameter k p.fits) i)

variable (x : Paints k) {Y : Action (M.G k.s k.z)}
  (e : Action.Match Y (H.target v x))
  (D₀ : MixedIntegral.Metric (LeviAction (p := p) v x.2))

def integrand (z t : Y.V) : Flag.compactGroup (position b r f k) → ℂ :=
  Flag.AtMatrix.integrand H.models (H.display v x)
    (H.linearMetric v x) D₀ (e.f z) (e.f t)

set_option maxHeartbeats 900000 in
/-- The isomorphism is used on the actual arguments. The measure is
Haar on the chosen real form's own compact subgroup, for both ordinary
induction and genuine induction. -/
theorem haar (h : Y.Simple) :
    ∃ Q : MixedIntegral.Metric Y, ∀ z t,
      Integrable (H.integrand v x e D₀ z t) Measure.haar ∧
      Q.form.B z t = ∫ k, H.integrand v x e D₀ z t k ∂Measure.haar := by
  obtain ⟨Q,hQ⟩ := Flag.AtMatrix.compact_integral H.models (H.display v x)
    (H.linearMetric v x) D₀ (TypeAPacket.matched_simple e h)
  exact ⟨Q.along e,fun z t ↦ hQ (e.f z) (e.f t)⟩

end MixedParameter.Direct

end BMSZ.Theory
