import CombUnipotent.Theory.MixedParameterDetAction

/-! # Comparing the two ordinary normalized inductions -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module InducedUnitary MeasureTheory
variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {L : A.Linear}
  (u : Position C S s z) (v : Position C R s w)
  (o : hp.adapted.space.gradingSignature = R.signs)
  (e : L.quaternionic = quaternionic S.sig.kind) (n : finrank ℂ P = L.rows.sum)
  (d : R.toClassicalGroup.CoverData) (hs : s ≠ .M)
  {F : GLUnitary.Family L} {x : L.model.U} {y : T.A}
  {Z : Action (T.G s z)} (A : Integration u P)

open Analysis.OpenCell.Compact (Direction)

namespace Plain
variable {hp u v o e n d hs A} {y' : T.A} {Z' : Action (T.G s z)}
  (m : Plain hp u v o e n d hs A F x y Z)
  (m' : Plain hp u v o e n d hs A F x y' Z')

def pair (h : m.model.Full) (h' : m'.model.Full) :
    SmoothInduction.Pair (F.rep x) (T.rep s w y) (T.rep s w y') Z Z' (det u) (det v) where
  top := domainTopology u
  Q := groupQ u P
  K := compactGroup u
  meas := measurable u
  dk := Measure.haar (G := compactGroup u)
  A := A
  S := m.model.sections
  S' := m'.model.sections
  agree _ := rfl
  flag := flagAction hp u v o e n d hs
  Z := {j : ℝ → Domain u | Direction j}
  dirs _ hj := hj
  orig := h
  other := h'
  cont := det_continuous u

theorem intertwiner (h : m.model.Full) (h' : m'.model.Full)
    (i : CharacterIso (T.rep s w y) (T.rep s w y') (det v)) :
    Nonempty (Action.Match (GoodTower.twist (det u) Z) Z') :=
  (m.pair m' h h').intertwiner i

end Plain
end Flag

end BMSZ.Theory.MixedParameter
