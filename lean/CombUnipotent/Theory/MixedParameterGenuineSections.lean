import CombUnipotent.Theory.MixedParameterPlainSections

/-! # Genuine normalized induction in the coordinates of the covering group -/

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

structure Covered (F : GLUnitary.Family L) (x : L.model.U) (y : C.Unip R.rows .M w)
    (Z : Action (T.G .M z)) where
  model : AtLevi (G := Domain u) A l.map (MetaplecticLevi.action v d F hr x y) Z
  values : ∀ (a : (GLUnitary.covered hr (F.rep x)).V) (b : (T.rep .M w y.val).V),
    ∃ t, model.realize t 1 = Analysis.pureTensor a b

namespace Covered
variable {hp u v o n c d hr l A}
  {F : GLUnitary.Family L} {x : L.model.U} {y : C.Unip R.rows .M w}
  {Z : Action (T.G .M z)} (m : Covered hp u v o n c d hr l A F x y Z)

def product : Model (G := Domain u) v d F hr x y Z where
  Q := groupQ u P
  K := compactGroup u
  dk := Measure.haar (G := compactGroup u)
  split := A
  sections := m.model.sections
  prescribed := m.values

include m in
theorem atFlag (rows : R.rows = good S.rows .M) : AtFlag C S P z w F x y.val u Z := by
  let : TopologicalSpace (T.G .M z) := domainTopology u
  exact .metaplectic c v d rows hr y.property m.product
    ⟨rfl,metaplectic hp u v o n,l.map,fun _ ↦ rfl,l.over,l.separate⟩

end Covered
end Flag

end BMSZ.Theory.MixedParameter
