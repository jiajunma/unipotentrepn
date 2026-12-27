import CombUnipotent.Theory.MixedParameterAtLevi

/-! # Ordinary normalized induction in matrix coordinates -/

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

/-- Elementary values use the original inducing factors. -/
structure Plain (F : GLUnitary.Family L) (x : L.model.U) (y : T.A) (Z : Action (T.G s z)) where
  model : AtLevi (G := Domain u) A (plainLevi hp u v o e n d hs)
    (tensor (F.rep x) (T.rep s w y)) Z
  values : ∀ (a : (F.rep x).V) (b : (T.rep s w y).V),
    ∃ t, model.realize t 1 = Analysis.pureTensor a b

namespace Plain
variable {hp u v o e n d hs A}
  (m : Plain hp u v o e n d hs A F x y Z)

def product : ProductSections (F.rep x) (T.rep s w y) Z where
  top := domainTopology u
  Q := groupQ u P
  K := compactGroup u
  compact := compactSpace u
  meas := measurable u
  opens := inferInstanceAs (OpensMeasurableSpace (compactGroup u))
  dk := Measure.haar (G := compactGroup u)
  finite := inferInstanceAs (IsFiniteMeasureOnCompacts (Measure.haar (G := compactGroup u)))
  support := inferInstanceAs (Measure.haar (G := compactGroup u)).IsOpenPosMeasure
  split := A
  sections := m.model.sections
  prescribed := m.values

include m in
theorem atFlag : AtFlag C S P z w F x y u Z := .plain hs m.product rfl

end Plain
end Flag

end BMSZ.Theory.MixedParameter
