import CombUnipotent.Cartans.RealParameterSimple

/-! # Conjugating the final simple reflection in types B, C and D -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots Dynkin
variable {I : Type} {n : ℕ} (e : Fin n ≃ I) [DecidableEq I]

theorem move_pair {a b i j : I} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Perm I, p a = i ∧ p b = j := by
  have hi : i ≠ swap a i b := by
    rw [ne_eq, eq_comm, swap_apply_eq_iff, swap_apply_right]
    exact hab.symm
  exact ⟨swap (swap a i b) j * swap a i,
    by rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hi hij],
    by rw [Perm.mul_apply, swap_apply_left]⟩

theorem move_flip (p : Perm I) (i : I) :
    permute p * SignedPerm.flip i = SignedPerm.flip (p i) * permute p := by
  apply SignedPerm.ext
  · simp [SignedPerm.flip]
  · ext j
    simp [SignedPerm.flip]

variable {d : Dynkin} (K : Subgroup (SignedPerm I)) (h : ∀ u, Simple e d u → u ∈ K)
include h

theorem all_flips (ha : axes d) (i : I) : SignedPerm.flip i ∈ K := by
  have hi := (e.symm i).isLt
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : SignedPerm.flip (e j) ∈ K := h _ (Or.inr (Or.inl
    ⟨ha,j,by dsimp [j]; omega,rfl⟩))
  have hp := all_perms e K h (swap (e j) i)
  have hu := K.mul_mem hp hj
  rw [move_flip,swap_apply_left] at hu
  exact (K.mul_mem_cancel_right hp).mp hu

theorem pair_flips {i j : I} (hij : i ≠ j) (hd : d = D) :
    SignedPerm.flip i * SignedPerm.flip j ∈ K := by
  have hn : 2 ≤ n := by
    have hne := e.symm.injective.ne hij
    omega
  let a : Fin n := ⟨n-2,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have hab : e a ≠ e b := e.injective.ne (by
    intro he
    have hh : n-2 = n-1 := congrArg Fin.val he
    omega)
  have hp : plus (e a) (e b) ∈ K := h _ (Or.inr (Or.inr
    ⟨hd,a,b,by dsimp [a,b]; omega,by dsimp [b]; omega,rfl⟩))
  rw [plus,mul_assoc] at hp
  have hk := (K.mul_mem_cancel_left (all_perms e K h _)).mp hp
  obtain ⟨p,ha,hb⟩ := move_pair hab hij
  have hu := K.mul_mem (all_perms e K h p) hk
  rw [← mul_assoc,move_flip,ha,mul_assoc,move_flip,hb,← mul_assoc] at hu
  exact (K.mul_mem_cancel_right (all_perms e K h p)).mp hu

theorem contains_simple [Fintype I] : weyl I d ≤ K := by
  rw [← eq_6_10]
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨i,j,_,rfl⟩|⟨hd,i,j,hij,rfl⟩|⟨ha,i,rfl⟩)
  · exact all_perms e K h _
  · rw [plus,mul_assoc]
    apply K.mul_mem (all_perms e K h _)
    by_cases he : d = D
    · exact pair_flips e K h hij he
    have ha : axes d := by cases d <;> simp_all [axes]
    exact K.mul_mem (all_flips e K h ha i) (all_flips e K h ha j)
  · exact all_flips e K h ha i

end BMSZ.Counting.RealTorus.Coherent.Signed
