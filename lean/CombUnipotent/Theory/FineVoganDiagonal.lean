import CombUnipotent.Theory.FineVoganFactors

/-! # The actual split quotient of the product of triangular groups -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open GoodUnitary (Slots)
open GLPrincipal (upper diagonal diagonal_ne)
variable {b : DualPart} {n : ℕ} (e : Slots b ≃ Fin n)

def coordinates : upper b →* Torus n where
  toFun g i := Units.mk0 (diagonal g (e.symm i)) (diagonal_ne _ _)
  map_one' := by
    funext i
    apply Units.ext
    exact Matrix.one_apply_eq _
  map_mul' g k := by
    funext i
    apply Units.ext
    exact GLPrincipal.diagonal_mul g k _

theorem coordinates_apply (g : upper b) (i : Fin n) :
    (coordinates e g i).val = diagonal g (e.symm i) := rfl

theorem coordinates_continuous : Continuous (coordinates e) := by
  apply continuous_pi
  intro i
  rw [Units.continuous_iff]
  refine ⟨GLPrincipal.diagonal_continuous _,?_⟩
  simp_rw [Units.val_inv_eq_inv_val,coordinates_apply]
  exact (GLPrincipal.diagonal_continuous _).inv₀ fun g ↦ diagonal_ne g _

def diagonalBlocks (a : Torus n) : upper b :=
  ⟨fun j ↦ Matrix.GeneralLinearGroup.diagonal fun i ↦ a (e ⟨j,i⟩),
    fun _ ↦ Matrix.blockTriangular_diagonal _⟩

theorem coordinates_diagonal (a : Torus n) : coordinates e (diagonalBlocks e a) = a := by
  funext i
  apply Units.ext
  rw [coordinates_apply]
  obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective i
  rw [Equiv.symm_apply_apply]
  exact Matrix.diagonal_apply_eq (fun i ↦ (a (e ⟨j,i⟩)).val) t

theorem coordinates_surjective : Function.Surjective (coordinates e) :=
  fun a ↦ ⟨_,coordinates_diagonal e a⟩

theorem product (x : Param (Fin n)) :
    (character x).comp (coordinates e) = GLPrincipal.character x e := by
  apply MonoidHom.ext
  intro g
  change (∏ i, GLPrincipal.term x i (coordinates e g i).val) =
    ∏ t : Slots b, GLPrincipal.term x (e t) (diagonal g t)
  rw [← Equiv.prod_comp e]
  simp only [coordinates_apply,Equiv.symm_apply_apply]

theorem read (x : Param (Fin n)) (a : Torus n) :
    GLPrincipal.character x e (diagonalBlocks e a) = character x a := by
  rw [← product,MonoidHom.comp_apply,coordinates_diagonal]

end BMSZ.Theory.FineVogan
