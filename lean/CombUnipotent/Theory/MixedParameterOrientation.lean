import CombUnipotent.Theory.MixedParameterLocal

/-! # Choosing the signs locally on the real groups -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (b : Catalog D M)

/-- The only orientation data concern the positive very even
quaternionic parameters. Each evaluation is on one fixed real group. -/
def Oriented : Prop :=
  ∀ k : Key, Exceptional k.xs k.s → ∃ flip, Evaluated D k (Fibre b k flip) .II

namespace Oriented
variable {b} (h : Oriented b) (k : Key)

def selector : Key → Bool :=
  fun l ↦ if e : Exceptional l.xs l.s then !(h l e).choose else false

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem ordinary_sign (hn : ¬Exceptional k.xs k.s) : h.selector k = false :=
  dite_eq_right hn

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem evaluated (he : Exceptional k.xs k.s) :
    Evaluated D k (Fibre b k (opposite h.selector k)) .II := by
  rw [opposite,selector,dite_eq_left he,Bool.not_not]
  exact (h k he).choose_spec

variable (r : M.Registered)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))

omit hRegularCharacters hFamilyOrder hGeometricCut in
include a in
theorem second : Second b r h.selector k (scope b r) := by
  intro he
  obtain ⟨p,hp,⟨e⟩,hr,hk,hz,hi⟩ := (h.evaluated k he).connected
  exact ⟨p,hp,⟨(fibre b k r (opposite h.selector) a).trans e⟩,hr,hk,hz,hi⟩

include a in
theorem empty (he : Exceptional k.xs k.s) :
    IsEmpty ((charts b r (opposite h.selector)).Unip k.xs k.s k.z) :=
  oriented_empty (S := stage b k (h.selector k)) ((h.second k r a) he) he

end Oriented

end BMSZ.Theory.MixedParameter
