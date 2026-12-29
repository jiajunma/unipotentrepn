import CombUnipotent.Symmetric.MarkedTopMaps
import CombUnipotent.Symmetric.MarkedTopLines

/-! # Simple topological actions up to continuous equivariant isomorphism -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory

variable {G : Type} [Group G]

/-- Simplicity refers to closed invariant subspaces of the given topological action. -/
abbrev SimpleObject (A : Set (Action G)) := {X : Action G // X ∈ A ∧ X.Simple}

def simpleSetoid (A : Set (Action G)) : Setoid (SimpleObject A) where
  r X Y := ∃ f : X.val.V ≃L[ℂ] Y.val.V, ∀ g v, f (X.val.act g v) = Y.val.act g (f v)
  iseqv := {
    refl := fun X ↦ ⟨ContinuousLinearEquiv.refl ℂ X.val.V, fun _ _ ↦ rfl⟩
    symm := fun {X Y} h ↦ equivariant_symm X.val Y.val h
    trans := fun {X Y Z} h k ↦ equivariant_trans X.val Y.val Z.val h k }

abbrev simpleClasses (A : Set (Action G)) := Quotient (simpleSetoid A)

variable {A B : Set (Action G)}

def topClass (X : SimpleObject A) : simpleClasses A := Quotient.mk _ X

theorem topClass_eq (X Y : SimpleObject A) :
    topClass X = topClass Y ↔
      ∃ f : X.val.V ≃L[ℂ] Y.val.V, ∀ g v, f (X.val.act g v) = Y.val.act g (f v) :=
  ⟨Quotient.exact, fun h ↦ @Quotient.sound _ (simpleSetoid A) X Y h⟩

def includeObject (h : A ⊆ B) (X : SimpleObject A) : SimpleObject B :=
  ⟨X.val, h X.property.1, X.property.2⟩

def includeClasses (h : A ⊆ B) : simpleClasses A → simpleClasses B :=
  Quotient.map (includeObject h) (fun _ _ e ↦ e)

theorem includeClasses_apply (h : A ⊆ B) (X : SimpleObject A) :
    includeClasses h (topClass X) = topClass (includeObject h X) := rfl

variable [IsMulCommutative G]

theorem nonzero_intertwiner_iff (X Y : SimpleObject A)
    [FiniteDimensional ℂ X.val.V] [FiniteDimensional ℂ Y.val.V] :
    (∃ f : X.val.V →L[ℂ] Y.val.V, X.val.Intertwines Y.val f ∧ f ≠ 0) ↔
      topClass X = topClass Y := by
  rw [topClass_eq]
  refine ⟨?_, equivariant_nonzero _ _ X.property.2⟩
  rintro ⟨f, hf, hn⟩
  apply (character_eq_iff X.val Y.val X.property.2 Y.property.2).mp
  exact intertwiner_detects_character _ _ f hf hn _ _
    (ofSimple X.val X.property.2).character_apply (ofSimple Y.val Y.property.2).character_apply

theorem reverse_intertwiner_iff (X Y : SimpleObject A)
    [FiniteDimensional ℂ X.val.V] [FiniteDimensional ℂ Y.val.V] :
    (∃ f : Y.val.V →L[ℂ] X.val.V, Y.val.Intertwines X.val f ∧ f ≠ 0) ↔
      topClass X = topClass Y :=
  (nonzero_intertwiner_iff Y X).trans eq_comm

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
