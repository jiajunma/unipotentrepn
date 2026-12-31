import CombUnipotent.Theory.GoodIntegralPrepared

/-! # A parabolic chart evaluated on the prescribed witness -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

attribute [local instance] GoodCharacter.expanded_character

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  {domain : LiftDomain} (m : GoodParabolic.Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  {X : Smooth (L.obj p.tail)} (h : W.Admits C L domain p.tail X)
  (w : Witness X)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

include e hv hc ez h in
theorem prepared :
    Prepared (L.labels p) (L.labels p.tail) hd m.Z.family (m.selectedLift X) w := by
  let r := m.action.differential _ (incoming (L.labels p) (L.labels p.tail) hd m.Z.family) X
  let last := d.last c (L.labels p) (b.out p)
  have he := make_selected (L.labels p) (L.labels p.tail) hd m.Z.family last X m.Z.tests m.same r
    m.Z.readings z ez
  exact prepare (D := W.bind C (GoodCharacter.expanded D))
    (L.labels p) (L.labels p.tail) hd m.Z.family (m.selectedLift X) w a e z ez
    (Or.inr ⟨z,_,ez⟩) (Or.inr ⟨a,_,e⟩) (m.selected_registered X h.series)
    (m.characters X) he m.Z.tests m.Z.readings h.series (principal m a e hv hc h w)

include e hv hc ez in
theorem along {D₀ : LocalData} [Fact (LocalData.CharacterActionOn D₀)] [Fact (LocalData.PrimitiveOn D₀)] (r : RegisteredPlan D₀ L)
    (hs : W.Admits C L domain p.tail (r.plan.rep p.tail) := by exact r.plan.series p.tail) :
    Prepared (L.labels p) (L.labels p.tail) hd m.Z.family
      (m.selectedLift (r.plan.rep p.tail)) (chain r.plan p.tail) :=
  prepared m a e hv hc hs (chain r.plan p.tail) z ez

end BMSZ.Theory.GoodIntegral
