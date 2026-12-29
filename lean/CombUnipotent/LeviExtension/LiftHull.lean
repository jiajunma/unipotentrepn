import CombUnipotent.LeviExtension.ColumnChart

/-! # Adjoining finitely many lifts to a lattice under the scaled operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y J : Type} [AddCommGroup Y] [Module Plane Y]

def Preserves (D : J → End Plane Y) (P : Submodule Plane Y) : Prop :=
  ∀ a x, x ∈ P → D a x ∈ P

/-- The smallest coefficient submodule containing the initial lattice
and the chosen homogeneous lifts, stable under all the scaled operators. -/
def enlarge (A : Submodule Plane Y) (D : J → End Plane Y) (T : Finset Y) :
    Submodule Plane Y :=
  sInf {P | A ≤ P ∧ (T : Set Y) ⊆ P ∧ Preserves D P}

variable {A : Submodule Plane Y} {D : J → End Plane Y} {T : Finset Y}

theorem original_le : A ≤ enlarge A D T := by
  intro x hx
  exact Submodule.mem_sInf.mpr fun _ hp ↦ hp.1 hx

theorem lifts_mem : (T : Set Y) ⊆ enlarge A D T := by
  intro x hx
  exact Submodule.mem_sInf.mpr fun _ hp ↦ hp.2.1 hx

theorem enlarged_stable : Preserves D (enlarge A D T) := by
  intro a x hx
  exact Submodule.mem_sInf.mpr fun P hp ↦ hp.2.2 a x (Submodule.mem_sInf.mp hx P hp)

theorem enlarge_le {P : Submodule Plane Y} (h : A ≤ P) (ht : (T : Set Y) ⊆ P)
    (hp : Preserves D P) : enlarge A D T ≤ P :=
  sInf_le (show P ∈ {P | A ≤ P ∧ (T : Set Y) ⊆ P ∧ Preserves D P} from ⟨h,ht,hp⟩)

theorem enlarge_twice (D : J → End Plane Y) (A : Submodule Plane Y)
    (S T : Finset Y) [DecidableEq Y] :
    enlarge (enlarge A D S) D T = enlarge A D (S ∪ T) := by
  apply le_antisymm
  · apply enlarge_le _ _ enlarged_stable
    · exact enlarge_le original_le
        (fun x hx ↦ lifts_mem (Finset.mem_union_left _ hx)) enlarged_stable
    · exact fun x hx ↦ lifts_mem (Finset.mem_union_right _ hx)
  · refine enlarge_le (original_le.trans original_le) ?_ enlarged_stable
    intro x hx
    rcases Finset.mem_union.mp hx with hs|ht
    · exact original_le (lifts_mem hs)
    · exact lifts_mem ht

end BMSZ.Theory.LeviExtension.CompactLift
