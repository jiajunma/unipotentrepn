import CombUnipotent.Howe.SmoothLabels
import CombUnipotent.Theory.GeneralLinearUnitaryCharacter

/-!
# A set of representatives for an entire smooth category

The injection into a common small type allows the same construction
at every level of a theta tower. Only labels realized by actual
objects are admitted.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

variable {S : ClassicalGroup} (d : S.CoverData) {α : Type} (ι : Label S.G → α)

def admitted : Set α :=
  {a | ∃ X : Action S.G, CasselmanWallach d (operators X) ∧ ι (label X) = a}

def model (a : α) : Action S.G :=
  if h : a ∈ admitted d ι then h.choose else GLUnitary.line 1

theorem model_spec {a : α} (ha : a ∈ admitted d ι) :
    CasselmanWallach d (operators (model d ι a)) ∧ ι (label (model d ι a)) = a := by
  rw [model,dite_eq_left ha]
  exact ha.choose_spec

theorem model_covers (hi : Function.Injective ι) {X : Action S.G}
    (hx : CasselmanWallach d (operators X)) :
    Nonempty (Action.Match X (model d ι (ι (label X)))) :=
  (label_iff hx).mp (hi (model_spec d ι ⟨X,hx,rfl⟩).2.symm)

def representatives (hi : Function.Injective ι) :
    Representatives (model d ι) (admitted d ι) where
  cw := (smoothCategory d).cw
  member _ ha := (model_spec d ι ha).1
  complete X hx := ⟨ι (label X),⟨X,hx,rfl⟩,model_covers d ι hi hx⟩
  separate _ ha _ hb h := by
    obtain ⟨m⟩ := h
    exact (model_spec d ι ha).2.symm.trans
      ((congrArg ι (label_eq m)).trans (model_spec d ι hb).2)

theorem label_model (hi : Function.Injective ι) {X : Action S.G}
    (hx : CasselmanWallach d (operators X)) :
    (representatives d ι hi).label (X := X) hx = ι (label X) :=
  (representatives d ι hi).unique (X := X) hx _ ⟨X,hx,rfl⟩ (model_covers d ι hi hx).some

end BMSZ.Howe.SmoothTower
