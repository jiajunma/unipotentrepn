import CombUnipotent.Theory.MixedParameterSectionChange

/-! # Replacing the first ordinary inducing factor -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Analysis (CompletedTensor pureTensor)

theorem on_first {G H : Type} [_root_.Group G] [_root_.Group H] {X X' : Action G}
    (e : Action.Match X X') (Y : Action H) (x : X.V) (y : Y.V) :
    (Langlands.product e Y).f (pureTensor x y) = pureTensor (e.f x) y :=
  CompletedTensor.congr_pure (GoodTower.equivalence e) (ContinuousLinearEquiv.refl ℂ Y.V) x y

end Flag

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

namespace Plain
variable {hp u v o e n d hs A} {F' : GLUnitary.Family L}
  (m : Plain hp u v o e n d hs A F x y Z) (i : Action.Match (F.rep x) (F'.rep x))

def change : Plain hp u v o e n d hs A F' x y Z where
  model := m.model.change (Langlands.product i (T.rep s w y))
  values a b := by
    obtain ⟨a,rfl⟩ := i.onto a
    obtain ⟨t,ht⟩ := m.values a b
    exact ⟨t,(congrArg (Langlands.product i (T.rep s w y)).f ht).trans (on_first i (T.rep s w y) a b)⟩

theorem change_full (h : m.model.Full) : (m.change i).model.Full :=
  m.model.change_full _ h

end Plain
end Flag

end BMSZ.Theory.MixedParameter
