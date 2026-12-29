import CombUnipotent.LeviExtension.LineColumns
import CombUnipotent.LeviExtension.LineFibre
import CombUnipotent.LeviExtension.LatticeFamily

/-! # Surjectivity at zero from the finite supports of the constant sections -/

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

variable (hk : Stable E.ρ A) (hd : Preserves E.D A)
  {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

theorem onto_of_blocks (C : (E.lattice hk hd).ConstantSections Scalars)
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (E.column (b j)))) :
    Function.Surjective (E.atZero hk hd) := by
  apply E.fibre_onto
  rw [eq_top_iff,← C.generates]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨j,hj⟩ := hx x
  have h : Set.range (E.column (b j)) ⊆ Set.range E.e := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  exact Submodule.span_mono h hj

end LocalEvaluation
end BMSZ.Theory.LeviExtension
