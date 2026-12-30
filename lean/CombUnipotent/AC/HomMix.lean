import CombUnipotent.AC.HomPreserve

/-! # The mixed creation matrix and its dual -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Bool}
  {A B C D : Matrix ι ι ℂ}

def mix (s : ι → Bool) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if s j then A i j else B i j

omit [Fintype ι] in
theorem mix_id (s : ι → Bool) : mix s 1 1 = 1 := by
  ext i j
  simp only [mix,Matrix.of_apply,ite_self]

omit [DecidableEq ι] in
theorem mix_mul (A B : Matrix ι ι ℂ) (hc : Respects s C) (hd : Respects s D) :
    mix s A B * mix s C D = mix s (A * C) (B * D) := by
  ext i j
  simp only [Matrix.mul_apply,mix,Matrix.of_apply]
  by_cases hj : s j = true
  · simp only [ite_eq_left hj]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : s k = s j
    · rw [ite_eq_left (h.trans hj)]
    rw [hc k j h,mul_zero,mul_zero]
  simp only [ite_eq_right hj]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : s k = s j
  · rw [ite_eq_right (fun hk ↦ hj (h.symm.trans hk))]
  rw [hd k j h,mul_zero,mul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem mix_transpose (ha : Respects s A) (hb : Respects s B) :
    (mix s A B)ᵀ = mix s Aᵀ Bᵀ := by
  ext i j
  simp only [mix,Matrix.of_apply,Matrix.transpose_apply]
  by_cases h : s j = s i
  · rw [h]
  simp only [ha j i h,hb j i h,ite_self]

theorem mix_dual (ha : Respects s A) (hb : Respects s B) (h : Aᵀ * B = 1) :
    (mix s A B)ᵀ * mix s B A = 1 := by
  have h' : Bᵀ * A = 1 := by
    rw [← Matrix.transpose_transpose A,← Matrix.transpose_mul,h,Matrix.transpose_one]
  rw [mix_transpose ha hb,mix_mul _ _ hb ha,h,h',mix_id]

end BMSZ.AC.TypeA.HomCompact
