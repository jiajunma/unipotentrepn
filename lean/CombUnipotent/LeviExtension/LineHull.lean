import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.LineGeneration

/-! # The local image of a finite scaled Lie hull -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift
namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}
/-- Inverse image of a local submodule under evaluation at $(1,z)$. -/
def preimage (P : Submodule Scalars X) : Submodule Plane Y where
  carrier := {y | E.e y ∈ P}
  zero_mem' := show E.e 0 ∈ P by rw [map_zero]; exact P.zero_mem
  add_mem' := by
    intro y z hy hz
    change E.e (y + z) ∈ P
    rw [map_add]
    exact P.add_mem hy hz
  smul_mem' := by
    intro r y hy
    change E.e (r • y) ∈ P
    rw [E.coeff]
    exact P.smul_mem _ hy

omit [IsScalarTower ℂ Scalars X] in
theorem hull_image (S : Finset Y) (P : Submodule Scalars X) (hs : ∀ y ∈ S, E.e y ∈ P)
    (hd : ∀ a x, x ∈ P → M.D a x ∈ P) : E.image (enlarge ⊥ E.D S) ≤ P := by
  have hu : Preserves E.D (E.preimage P) := by
    intro a y hy
    change E.e (E.D a y) ∈ P
    rw [E.lie]
    exact hd a _ hy
  have hl : enlarge ⊥ E.D S ≤ E.preimage P :=
    enlarge_le bot_le (fun x hx ↦ hs x hx) hu
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact hl hy

theorem generated (hk : Stable E.ρ A) (hd : Preserves E.D A)
    (S : Finset Y) (hS : A = enlarge ⊥ E.D S) :
    ((E.lattice hk hd).localAxis (E.closed hk hd) (E.parameter_action hk hd)).Generated := by
  classical
  subst A
  apply ParameterLattice.Axis.generated_of_finite _ (S.image E.e)
  · rintro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact E.mem_image (lifts_mem hy)
  · intro P hs hp
    exact fun _ hx ↦ E.hull_image S P (fun _ hy ↦ hs (Finset.mem_image_of_mem _ hy)) hp hx

end LocalEvaluation
end BMSZ.Theory.LeviExtension
