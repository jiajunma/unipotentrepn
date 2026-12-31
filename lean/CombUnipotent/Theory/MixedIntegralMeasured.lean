import CombUnipotent.Theory.MixedIntegralSampledGram
import CombUnipotent.Theory.MixedIntegralPairMetric
import CombUnipotent.Theory.GoodIntegralActualMoments
import CombUnipotent.Theory.GoodIntegralResult

/-! # Measured induction on the plan used to compute the residual cycle -/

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

namespace GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

open MixedParameter MeasureTheory

variable {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F}
  {p : Flag (enlarged b) k} (H : Direct (enlarged b) r f k d p)
  (x : Paints k) {Y : Action (M.G k.s k.z)}

/-- The plan, cycles, product estimates and both compact integrals all
belong to the same witness at the residual parameter. -/
def MeasuredInduction (Y : Action (M.G k.s k.z)) : Prop :=
  ∃ e : Action.Match Y (H.target m.realized x),
    induces k.s (d.series.action (H.input m.realized x).1)
      (Direct.LeviAction (p := p) m.realized x.2) (H.target m.realized x) ∧
    ∃ W : m.ResidualIntegral x.2 p,
      W.plan = m.parabolic.registered.plan ∧ Computed W ∧
      Actual.MeasuredSteps W.plan ∧
      (∀ i : Actual.Index W.plan.toStages, ∀ g : Actual.Flag i, Actual.MeasuredFlag W.plan i g) ∧
      m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles (reducedParameter k p.fits) W ∧
      ∃ Q : MixedIntegral.Metric Y, m.SampledGram H x e W Q ∧
        H.CompactIntegrals m.realized x e (m.residualMetric W) Q ∧ ∀ z t,
        let φ := H.integrand m.realized x e (m.residualMetric W) z t
        Integrable φ Measure.haar ∧ Q.form.B z t = ∫ g, φ g ∂Measure.haar

omit hRegularCharacters hFamilyOrder hGeometricCut in
set_option maxHeartbeats 1200000 in
theorem measured_iff :
    m.MeasuredInduction H x Y ↔ m.InducedHaar H x Y := by
  constructor
  · rintro ⟨e,i,W,_,_,_,_,c,v,Q,_,_,hq⟩
    exact ⟨e,i,W,c,v,Q,hq⟩
  rintro ⟨e,i,W,c,v,Q,hq⟩
  exact ⟨e,i,W,v.plan,W.computed,Actual.measured_steps _,Actual.measured_flag _,c,v,Q,
    m.sampled_gram H x e W Q (fun z t ↦ (hq z t).2),
    H.compact_integrals m.realized x e _ Q (fun z t ↦ (hq z t).2),hq⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem measured_induction (hy : Y.Simple) :
    m.MeasuredInduction H x Y ↔
      Nonempty (Action.Match (H.action (H.input m.realized x)) Y) :=
  (m.measured_iff H x).trans (m.induced_iff H x hy)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem measured_unitary (h : m.MeasuredInduction H x Y) : UnitaryLift.Unitarizable Y :=
  m.from_haar H x ((m.measured_iff H x).mp h)

end GoodSiegel.Data

end BMSZ.Theory
