import CombUnipotent.Theory.GenuineCartanDiagonal

/-! # Compact symplectic lifts of all signed permutations -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (Coord symplectic)
open scoped ComplexConjugate
variable {n : ℕ}

variable (g : SignedPerm (Fin n))

/-- Permute the real symplectic planes, rotating an inverted plane
by the given Cartan quarter turn. -/
def turn (x : Plane n) : Plane n :=
  (fun i ↦ if g.ε i = 1 then x.1 (g.π i) else x.2 (g.π i),
   fun i ↦ if g.ε i = 1 then x.2 (g.π i) else -x.1 (g.π i))

def back (x : Plane n) : Plane n :=
  (fun j ↦ if g.ε (g.π.symm j) = 1 then x.1 (g.π.symm j) else -x.2 (g.π.symm j),
   fun j ↦ if g.ε (g.π.symm j) = 1 then x.2 (g.π.symm j) else x.1 (g.π.symm j))

def rotate : Plane n ≃ₗ[ℂ] Plane n where
  toFun := turn g
  invFun := back g
  left_inv x := by ext i <;> simp [turn,back] <;> split <;> simp
  right_inv x := by ext i <;> simp [turn,back] <;> split <;> simp
  map_add' x y := by ext i <;> simp [turn] <;> split <;> ring
  map_smul' c x := by ext i <;> simp [turn]

theorem turn_form (x y : Plane n) :
    (symplectic n).B (turn g x) (turn g y) = (symplectic n).B x y := by
  change (turn g x).1 ⬝ᵥ (turn g y).2 - (turn g x).2 ⬝ᵥ (turn g y).1 =
    x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1
  simp only [dotProduct,← Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp g.π (fun i ↦ x.1 i * y.2 i - x.2 i * y.1 i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [turn]
  split <;> ring

def compact : (symplectic n).compactGroup := by
  refine ⟨rotate g,⟨turn_form g,?_⟩,?_⟩
  · intro x
    change star (turn g x) = turn g (star x)
    ext i <;> simp [turn]
  intro x
  change ((turn g x).2,-(turn g x).1) = turn g (x.2,-x.1)
  ext i <;> simp [turn]
  split <;> simp

theorem intertwine (a : Torus n) (x : Plane n) :
    turn g (scale a x) = scale (pull g a) (turn g x) := by
  ext i <;> by_cases he : g.ε i = 1 <;> simp [turn,scale,SplitVogan.pull_apply,he]

theorem rotates (a : Torus n) :
    (⟨(compact g).val,(compact g).property.1⟩ : (symplectic n).realGroup) * axis n a =
      axis n (pull g a) * ⟨(compact g).val,(compact g).property.1⟩ :=
  Subtype.ext (LinearEquiv.ext (intertwine g a))

end BMSZ.Theory.GenuineCartan
