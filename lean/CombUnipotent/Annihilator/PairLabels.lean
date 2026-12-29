import CombUnipotent.Annihilator.PairAction
import CombUnipotent.Annihilator.CyclicEquivalence

/-! # Small exhaustive labels for simple Harish-Chandra modules
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}

namespace HCModule

/-- Relations of all nonzero cyclic vectors in a simple pair.
The parameter space is small even though the space of all modules is not. -/
def relationSet (X : HCModule S) : Set (Submodule S.PairAlgebra S.PairAlgebra) :=
  {L | ∃ v : X.joint.V, v ≠ 0 ∧ PBW.relations X.joint v = L}

theorem same_relations {X Y : HCModule S} (h : X.Equivalent Y) :
    X.relationSet = Y.relationSet := by
  obtain ⟨e, he⟩ := (X.joint_equivalent Y).mpr h
  ext L
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e v, (map_ne_zero_iff e e.injective).mpr hv, (relations_map _ _ e he v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, (map_ne_zero_iff e e.injective).mp hw, relations_map _ _ e he v⟩

theorem equivalent_of_relations {X Y : HCModule S} (hx : X.Simple) (hy : Y.Simple)
    (h : X.relationSet = Y.relationSet) : X.Equivalent Y := by
  have sx := X.joint_simple.mpr hx
  have sy := Y.joint_simple.mpr hy
  letI : Nontrivial X.joint.V := sx.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.joint.V)
  have hm : PBW.relations X.joint v ∈ X.relationSet := ⟨v, hv, rfl⟩
  rw [h] at hm
  obtain ⟨w, hw, he⟩ := hm
  exact (X.joint_equivalent Y).mp
    (PBW.cyclic_equivalent (PBW.generates sx hv) (PBW.generates sy hw) he.symm)

end HCModule

namespace RealSetting

/-- Isomorphism classes of simple pairs encoded by their sets of relations. -/
abbrev SimpleIndex (S : RealSetting F) :=
  {L : Set (Submodule S.PairAlgebra S.PairAlgebra) //
    ∃ X : HCModule S, X.Simple ∧ X.relationSet = L}

/-- Choose one representative of each class, without assuming finite length
or finiteness of any block. -/
def simpleLabels (S : RealSetting F) : RealLabels S S.SimpleIndex where
  obj i := i.property.choose
  simple i := i.property.choose_spec.1
  exhaustive X hx := by
    let i : S.SimpleIndex := ⟨X.relationSet, X, hx, rfl⟩
    exact ⟨i, HCModule.equivalent_of_relations hx i.property.choose_spec.1
      i.property.choose_spec.2.symm⟩
  distinct i j h := Subtype.ext
    (i.property.choose_spec.2.symm.trans ((HCModule.same_relations h).trans j.property.choose_spec.2))

end RealSetting

end BMSZ.Counting.Continuation.AV
