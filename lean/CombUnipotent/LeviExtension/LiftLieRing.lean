import CombUnipotent.AC.ReesLieNoetherian
import CombUnipotent.LeviExtension.LiftHull
import CombUnipotent.LeviExtension.ColumnExtraction

/-! # The RS20 operator algebra on the two-parameter compact module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module BMSZ.AC

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)

/-- Multiplication by one of the two central parameters, or any
polynomial in them. -/
abbrev scalar (Y : Type) [AddCommGroup Y] [Module Plane Y] (r : Plane) :=
  algebraMap Plane (End Plane Y) r

abbrev part := Rees.lieAlgebraPart (scalar Y t) (scalar Y s) D

omit [Module ℂ Y] [IsScalarTower ℂ Plane Y] in
theorem scalar_central (r : Plane) (g : End Plane Y) : Commute (scalar Y r) g :=
  Algebra.commutes r g

theorem letter_mem (z : Z) : D z ∈ part D :=
  Algebra.subset_adjoin (Or.inr ⟨z,rfl⟩)

theorem scalar_mem (r : Plane) : scalar Y r ∈ part D := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    have h : scalar Y (MvPolynomial.C c) = algebraMap ℂ (End Plane Y) c := by
      apply LinearMap.ext
      intro y
      exact IsScalarTower.algebraMap_smul Plane c y
    rw [h]
    exact (part D).algebraMap_mem _
  | add p q hp hq =>
    rw [scalar,map_add]
    exact (part D).add_mem hp hq
  | mul_X p i hp =>
    rw [scalar,map_mul]
    apply (part D).mul_mem hp
    apply Algebra.subset_adjoin
    left
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem operator_closed {P : Submodule Plane Y} (h : Preserves D P)
    {f : End Plane Y} (hf : f ∈ part D) : ∀ y ∈ P, f y ∈ P := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with (rfl|rfl)|⟨z,rfl⟩
    · exact fun _ hy ↦ P.smul_mem t hy
    · exact fun _ hy ↦ P.smul_mem s hy
    · exact h z
  | algebraMap c => exact fun _ hy ↦ (P.restrictScalars ℂ).smul_mem c hy
  | add f g _ _ hf hg => exact fun y hy ↦ P.add_mem (hf y hy) (hg y hy)
  | mul f g _ _ hf hg => exact fun y hy ↦ hf _ (hg y hy)

theorem part_noetherian [Module.Finite ℂ Z]
    (h : ∀ x y, ∃ z, D x * D y - D y * D x = scalar Y t * D z) :
    IsNoetherianRing (part D) :=
  Rees.lie_part_noetherian _ _ D (scalar_central t) (scalar_central s) h

end BMSZ.Theory.LeviExtension.CompactLift
