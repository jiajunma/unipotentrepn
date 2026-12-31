import CombUnipotent.Theory.MixedIntegralResidual

/-! # Recognition by the outer integral with exactly the classified Levi inputs -/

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

/-- Both inputs to the outer compact integral and the result of
transporting it to the original action. -/
def InducedHaar (Y : Action (M.G k.s k.z)) : Prop :=
  ∃ e : Action.Match Y (H.target m.realized x),
    induces k.s (d.series.action (H.input m.realized x).1)
      (Direct.LeviAction (p := p) m.realized x.2) (H.target m.realized x) ∧
    ∃ W : m.ResidualIntegral x.2 p,
      m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles (reducedParameter k p.fits) W ∧
      ∃ Q : MixedIntegral.Metric Y, ∀ z t,
        let φ := H.integrand m.realized x e (m.residualMetric W) z t
        Integrable φ Measure.haar ∧ Q.form.B z t = ∫ g, φ g ∂Measure.haar

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem induced_iff (hY : Y.Simple) :
    m.InducedHaar H x Y ↔ Nonempty (Action.Match (H.action (H.input m.realized x)) Y) := by
  constructor
  · rintro ⟨e,_⟩
    rw [← H.pair_eq m.realized x]
    exact ⟨TypeAPacket.inverse e⟩
  rintro ⟨e⟩
  rw [← H.pair_eq m.realized x] at e
  let i := TypeAPacket.inverse e
  refine ⟨i,?_,m.induced_integral H x i hY⟩
  unfold MixedParameter.Direct.target
  rw [H.pair_eq]
  exact H.induced m.realized x

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem from_haar (h : m.InducedHaar H x Y) : UnitaryLift.Unitarizable Y := by
  obtain ⟨_,_,_,_,_,Q,_⟩ := h
  exact Q.unitary

end GoodSiegel.Data

end BMSZ.Theory
