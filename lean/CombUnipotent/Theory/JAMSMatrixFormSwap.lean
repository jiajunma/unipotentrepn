import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # From transpose on entries to symmetry on the whole space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_form_swap {n : ℕ} (M : Mat n) {ε : ℂ} (h : ∀ i j, M j i = ε * M i j) :
    ∀ x y, M.toBilin' y x = ε * M.toBilin' x y := by
  have he : LinearMap.BilinForm.flipHom M.toBilin' = ε • M.toBilin' := by
    apply LinearMap.BilinForm.toMatrix'.injective
    apply Matrix.ext
    intro i j
    simp only [LinearMap.BilinForm.toMatrix'_apply,
      LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.toBilin'_single]
    exact h i j
  intro x y
  simpa only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun B : LinearMap.BilinForm ℂ (Fin n → ℂ) ↦ B x y) he

end BMSZ.Theory.Paper.JAMS.Family
