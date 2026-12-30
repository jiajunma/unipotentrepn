import CombUnipotent.Howe.CenterConstant
import CombUnipotent.Howe.ProjectionTerminal
import CombUnipotent.Howe.CenterNative

/-!
# Central characters on a smooth action and its quotient

The differential comes from the velocity representation on the same
locally convex space. It is unique along the given generators, hence
intertwined by every continuous equivariant map.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator
variable {S : ClassicalGroup} (d : S.CoverData) {X Y : Action S.G}

def actionDiff (h : CasselmanWallach d (operators X)) :
    algebraAt d →ₐ[ℂ] Module.End ℂ X.V := by
  have := h.poly
  have := Moment.separating (X := X.V)
  exact (nativeModel d).action h.toSmoothModerate.weakAction

theorem action_compatible (h : CasselmanWallach d (operators X)) :
    Compatible (directions d) (operators X) (actionDiff d h) := by
  have := h.poly
  have := Moment.separating (X := X.V)
  exact (nativeModel d).compatible h.toSmoothModerate.weakAction
    (GoodDirections.Generators.add d (generators d))

variable {Z : Type} (z : centerAt d Z) (ys : DualPart)

theorem push_character {f : X.V →L[ℂ] Y.V} (hf : X.Intertwines Y f)
    (onto : Function.Surjective f) (hy : CasselmanWallach d (operators Y))
    {δ : algebraAt d →ₐ[ℂ] Module.End ℂ X.V}
    (g : Compatible (directions d) (operators X) δ)
    (c : Infinitesimal δ z.incl (z.character ys)) :
    Infinitesimal (actionDiff d hy) z.incl (z.character ys) := by
  have := hy.poly
  have := Moment.separating (X := Y.V)
  intro k y
  obtain ⟨x,rfl⟩ := onto y
  rw [← g.intertwine (action_compatible d hy) f hf,c,map_smul]

theorem match_character (i : Action.Match X Y)
    (hx : CasselmanWallach d (operators X)) (hy : CasselmanWallach d (operators Y)) :
    Infinitesimal (actionDiff d hx) z.incl (z.character ys) ↔
    Infinitesimal (actionDiff d hy) z.incl (z.character ys) := by
  let j := TypeAPacket.inverse i
  exact ⟨push_character d z ys i.intertwines i.onto hy (action_compatible d hx),
    push_character d z ys j.intertwines j.onto hx (action_compatible d hy)⟩

theorem operation_square (n : Bool) (e : Fin 2) (g : S.G) :
    (opChar d n e).val g * (opChar d n e).val g = 1 := by
  rw [opChar]
  split
  · exact sign_square d n g
  exact one_mul (1 : ℂ)

end BMSZ.Theory.Paper.Howe
