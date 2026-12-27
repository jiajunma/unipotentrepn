import CombUnipotent.Theory.MixedParameterPlainChange

/-! # Replacing the first genuine inducing factor on the central quotient -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module MetaplecticLevi InducedUnitary MeasureTheory
variable {T : Tower} {C : Charts T} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {L : A.Linear}
  (u : Position C S .M z) (v : Position C R .M w)
  (o : hp.adapted.space.gradingSignature = R.signs) (n : finrank ℂ P = L.rows.sum)
  (c : S.toClassicalGroup.CoverData) (d : R.toClassicalGroup.CoverData)
  (hr : L.quaternionic = false) (l : CoverLift hp u v o n c d)
  (A : Integration u P)

namespace Covered
variable {hp u v o n c d hr l A}
  {F F' : GLUnitary.Family L} {x : L.model.U} {y : C.Unip R.rows .M w}
  {Z : Action (T.G .M z)} (m : Covered hp u v o n c d hr l A F x y Z)
  (i : Action.Match (F.rep x) (F'.rep x))

def descended : Action.Match (MetaplecticLevi.action v d F hr x y)
    (MetaplecticLevi.action v d F' hr x y) :=
  Langlands.descend (quotient_onto v d L.rows)
    (Langlands.product (twisted hr i) (T.rep .M w y.val))

def change : Covered hp u v o n c d hr l A F' x y Z where
  model := m.model.change (descended i)
  values a b := by
    obtain ⟨a,rfl⟩ := (twisted hr i).onto a
    obtain ⟨t,ht⟩ := m.values a b
    exact ⟨t,(congrArg (descended (v := v) (d := d) (hr := hr) (y := y) i).f ht).trans
      (on_first (twisted hr i) (T.rep .M w y.val) a b)⟩

theorem change_full (h : m.model.Full) : (m.change i).model.Full :=
  m.model.change_full _ h

end Covered
end Flag

end BMSZ.Theory.MixedParameter
