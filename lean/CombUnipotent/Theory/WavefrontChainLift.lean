import CombUnipotent.Theory.WavefrontChainPrincipal

/-! # One parabolic comparison advances an aligned history -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {X Y : Smooth (L.obj p.tail)}

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

def rowLift (X : Smooth (L.obj p.tail)) : Theta (L.obj p) X x :=
  theta (L.labels p) (L.labels p.tail) hd m.Z.family m.same m.Z.tests
    (d.last c (L.labels p) (b.out p)) X m.action

omit hCharacterAction hPrimitive hSchmidVilonen hWavefrontInduction in
theorem row_registered (hx : Series p.tail X) : RegisteredRow (W.bind C D) (rowLift m X) := by
  have reg : RegisteredRow D (rowLift m X) :=
    ⟨frame (L.labels p) (L.labels p.tail) hd m.Z.family m.same m.Z.tests
      (d.last c (L.labels p) (b.out p)) X m.action m.tests,m.scope X hx,m.registered⟩
  exact Tensors.bound_iff.mpr ⟨reg,Tensors.assigned _ _ m.oscillator⟩

include e hv hc ez in
theorem ChartsAt.integrals (g : ChartsAt m P X) (q : Agreement m P X) (hx : Prefix W C L p.tail X) :
    IntegralStep (L.labels p) (L.labels p.tail) hd m.Z.family (rowLift m X) ∧
      Prefix W C L p (rowLift m X).rep := by
  obtain ⟨w,hw⟩ := g.principal_data m P a e hv hc q hx.series
  let f := m.action.differential _ (incoming (L.labels p) (L.labels p.tail) hd m.Z.family) X
  let last := d.last c (L.labels p) (b.out p)
  have h₁ := make_characters (L.labels p) (L.labels p.tail) hd m.Z.family last X m.Z.tests m.same f
  have h₂ := make_selected (L.labels p) (L.labels p.tail) hd m.Z.family last X m.Z.tests m.same f
    m.Z.readings z ez
  have step := actual_row (D := W.bind C (GoodCharacter.expanded D)) (L.labels p)
    (L.labels p.tail) hd m.Z.family a e z ez (Or.inr ⟨z,_,ez⟩) (Or.inr ⟨a,_,e⟩)
    (row_registered m hx.series) h₁ h₂ m.Z.tests m.Z.readings hx.series hw
  refine ⟨step,?_⟩
  rw [Prefix]
  exact ⟨step.series,fun _ ↦ ⟨X,rowLift m X,hx,h₁,
    (Tensors.bound_iff.mp (row_registered m hx.series)).2,.refl _⟩⟩

end BMSZ.Theory.WavefrontRow
