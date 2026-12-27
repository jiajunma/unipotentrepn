import CombUnipotent.Theory.MixedParameterMatrixBundle

/-! # Full sections and normalized induction on the atlas representatives -/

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

namespace Plain
variable {hp u v o e n d hs A} {Z' : Action (T.G s z)}
  (m : Plain hp u v o e n d hs A F x y Z)

def along (j : Action.Match Z' Z) : Plain hp u v o e n d hs A F x y Z' where
  model := m.model.along j
  values a b := by
    obtain ⟨t,ht⟩ := m.values a b
    obtain ⟨r,rfl⟩ := j.onto t
    exact ⟨r,ht⟩

end Plain
end Flag

namespace MatrixBundle
open Verified
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : MatrixBundle b r f k c p)

abbrev Source (b : Catalog D M) (r : M.Registered D) (f : Key → Bool) (k : Key)
    (c : TypeAPacket.Linear.Segments F) :=
  c.problem.model.U × (charts b r f).Residual k.xs k.s k.z

def value (x : Source b r f k c) : c.problem.model.U × residual b r k :=
  (x.1,residual_classes b r f k x.2)

theorem complete (a : b.Categories) (x : Source b r f k c) :
    SmoothInduction.CompleteModel (M.rep k.s k.z (H.bundle.label (value x))) := by
  have hx := (M.atlas k.s k.z).member _ (H.bundle.valid (value x))
  have e := a k.s k.z k.valid
  exact ⟨e.count _ hx,e.complete _ hx⟩

variable (hs : k.s ≠ .M)

abbrev plain (x : Source b r f k c) := Flag.AtMatrix.ordinary H.models hs x

abbrev labelled (x : Source b r f k c) :=
  (H.plain hs x).along (TypeAPacket.inverse (H.bundle.identifies (value x)))

def Full : Prop := ∀ x, (H.plain hs x).model.Full

theorem labelled_full (m : H.Full hs) (a : b.Categories) (x : Source b r f k c) :
    (H.labelled hs x).model.Full :=
  (H.plain hs x).model.along_full (m x) _ (H.complete a x)

end MatrixBundle

end BMSZ.Theory.MixedParameter
