import CombUnipotent.Theory.GoodIntegralFixedFlags
import CombUnipotent.Theory.SiegelPaperTheorem

/-! # The chosen integral plan in both parity branches -/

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

namespace GoodIntegral
open MixedParameter MeasureTheory GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  {d : GoodSiegel.Data b r}
  {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}
  (w : GoodSiegel.Row d q z)

/-- The plan in the actual integral, including the residual metric
which occurs inside the outer Haar integral in mixed parity. -/
def IntegralAt (R : LiftPlan) : Induced q z → Action (M.G s z) → Prop := by
  cases w with
  | good k _ =>
    exact fun i Y ↦
      let t := no_bad _ k.orbit k.z i
      ∃ W : Actual (b.position k r) k.orbit t (label k d.parabolic t) Y,
        W.plan = R ∧ d.IntegralCycles W.plan ∧ d.parabolic.VerifiedCycles k W
  | @mixed k f L F δ p H _ _ _ _ =>
    exact fun i Y ↦
      let x := Equiv.cast (GoodSiegel.induction_labels p.fits) i
      ∃ e : Action.Match Y (H.target d.realized x),
        induces k.s (δ.series.action (H.input d.realized x).1)
          (Direct.LeviAction (p := p) d.realized x.2) (H.target d.realized x) ∧
        ∃ W : d.ResidualIntegral x.2 p,
          W.plan = R ∧ d.IntegralCycles W.plan ∧
          d.parabolic.VerifiedCycles (reducedParameter k p.fits) W ∧
          ∃ Q : MixedIntegral.Metric Y, ∀ z t,
            let φ := H.integrand d.realized x e (d.residualMetric W) z t
            Integrable φ Measure.haar ∧ Q.form.B z t = ∫ g, φ g ∂Measure.haar
  | outside _ _ _ _ => exact fun _ _ ↦ False

set_option maxHeartbeats 1400000 in
theorem integral_at_iff (R : LiftPlan) (i : Induced q z) (Y : Action (M.G s z)) :
    IntegralAt w R i Y ↔ R = d.parabolic.registered.plan ∧ w.integral i Y := by
  cases w with
  | good k _ =>
    constructor
    · rintro ⟨W,h,i,v⟩
      exact ⟨h.symm.trans v.plan,W,i,v⟩
    · rintro ⟨rfl,W,i,v⟩
      exact ⟨W,v.plan,i,v⟩
  | mixed k _ _ _ _ _ =>
    constructor
    · rintro ⟨e,g,W,h,i,v,w⟩
      exact ⟨h.symm.trans v.plan,e,g,W,i,v,w⟩
    · rintro ⟨rfl,e,g,W,i,v,w⟩
      exact ⟨e,g,W,v.plan,i,v,w⟩
  | outside _ _ _ _ =>
    exact ⟨False.elim,And.right⟩

end GoodIntegral
end BMSZ.Theory
