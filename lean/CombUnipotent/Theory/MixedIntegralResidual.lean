import CombUnipotent.Theory.MixedIntegralAction
import CombUnipotent.Theory.ActualIntegralSiegelPacket

/-! # The computed Haar pairing of the residual group is the inducing metric -/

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

/-- For this particular flag the residual factor is the action already
calculated in the original good-parity catalog. -/
abbrev ResidualIntegral (i : Smaller k) (p : Flag (enlarged b) k) :=
  let j := reducedParameter k p.fits
  Actual (b.position j r) j.orbit i (label j m.parabolic i)
    (MixedParameter.Direct.LeviAction (p := p) m.realized i)

def residualMetric {i : Smaller k} (W : m.ResidualIntegral i p) :
    MixedIntegral.Metric (MixedParameter.Direct.LeviAction (p := p) m.realized i) :=
  ⟨W.form,W.continuous,W.definite,W.invariant⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
set_option maxHeartbeats 800000 in
theorem residual_integral (i : Smaller k) (p : Flag (enlarged b) k) :
    ∃ W : m.ResidualIntegral i p,
      m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles (reducedParameter k p.fits) W := by
  obtain ⟨W,hW⟩ := m.parabolic.matched_cycles (reducedParameter k p.fits) i
    (MixedParameter.Lift.same _)
  exact ⟨W,hW.plan.symm ▸ m.integral_cycles,hW⟩

omit hRegularCharacters hFamilyOrder hGeometricCut in
set_option maxHeartbeats 1100000 in
theorem induced_integral (e : Action.Match Y (H.target m.realized x)) (hY : Y.Simple) :
    ∃ W : m.ResidualIntegral x.2 p,
      m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles (reducedParameter k p.fits) W ∧
      ∃ Q : MixedIntegral.Metric Y, ∀ z t,
        let φ := H.integrand m.realized x e (m.residualMetric W) z t
        Integrable φ Measure.haar ∧ Q.form.B z t = ∫ g, φ g ∂Measure.haar := by
  obtain ⟨W,hW,hc⟩ := m.residual_integral x.2 p
  exact ⟨W,hW,hc,H.haar m.realized x e (m.residualMetric W) hY⟩

end GoodSiegel.Data

end BMSZ.Theory
