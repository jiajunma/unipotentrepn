import CombUnipotent.LeviExtension.LiftLieRing

/-! # Comparing the scaled Lie hull with a module over the operator algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)

def overPart {P : Submodule Plane Y} (h : Preserves D P) : Submodule (part D) Y where
  carrier := P
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  smul_mem' a y hy := operator_closed D h a.prop y hy

def coefficients (P : Submodule (part D) Y) : Submodule Plane Y where
  carrier := P
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  smul_mem' r _ hy := P.smul_mem (⟨_,scalar_mem D r⟩ : part D) hy

theorem coefficients_stable (P : Submodule (part D) Y) : Preserves D (coefficients D P) :=
  fun z _ hy ↦ P.smul_mem (⟨D z,letter_mem D z⟩ : part D) hy

theorem span_identity (A : Submodule Plane Y) (T : Finset Y) :
    overPart D (enlarged_stable (A := A) (D := D) (T := T)) =
      Submodule.span (part D) ((A : Set Y) ∪ (T : Set Y)) := by
  apply le_antisymm
  · let W := Submodule.span (part D) ((A : Set Y) ∪ (T : Set Y))
    change enlarge A D T ≤ coefficients D W
    exact enlarge_le (fun _ h ↦ Submodule.subset_span (Or.inl h))
      (fun _ h ↦ Submodule.subset_span (Or.inr h)) (coefficients_stable D W)
  · rw [Submodule.span_le]
    exact Set.union_subset (fun _ h ↦ original_le h) (fun _ h ↦ lifts_mem h)

theorem finite_hull (T : Finset Y) :
    Module.Finite (part D)
      (overPart D (enlarged_stable (A := ⊥) (D := D) (T := T))) := by
  apply Module.Finite.iff_fg.mpr
  refine ⟨T,?_⟩
  rw [span_identity,Submodule.span_union]
  have h : Submodule.span (part D) ((⊥ : Submodule Plane Y) : Set Y) = ⊥ := by
    simp
  rw [h]
  simp

theorem enlarged_finite (S T : Finset Y) :
    Module.Finite (part D) (overPart D
      (enlarged_stable (A := enlarge ⊥ D S) (D := D) (T := T))) := by
  classical
  rw [show overPart D (enlarged_stable (A := enlarge ⊥ D S) (D := D) (T := T)) =
      overPart D (enlarged_stable (A := ⊥) (D := D) (T := S ∪ T)) from
    SetLike.ext' (congrArg (fun P : Submodule Plane Y ↦ (P : Set Y)) (enlarge_twice D ⊥ S T))]
  exact finite_hull D (S ∪ T)

theorem enlarged_noetherian [Module.Finite ℂ Z]
    (h : ∀ x y, ∃ z, D x * D y - D y * D x = scalar Y t * D z)
    (S T : Finset Y) :
    IsNoetherian (part D) (overPart D
      (enlarged_stable (A := enlarge ⊥ D S) (D := D) (T := T))) := by
  have := part_noetherian D h
  exact isNoetherian_of_fg_of_noetherian _ (Module.Finite.iff_fg.mp (enlarged_finite D S T))

end BMSZ.Theory.LeviExtension.CompactLift
