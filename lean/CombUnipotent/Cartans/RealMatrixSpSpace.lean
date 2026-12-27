import CombUnipotent.Cartans.RealMatrixSpForm

/-! # The classical space attached to normalized paired weight data -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

namespace Data
variable (D : Data I)

variable [Fintype I]

def space : ClassicalSpace (Vec I) where
  ε := D.ε
  d := D.d
  ε_sq := D.ε_sq
  d_sq := D.d_sq
  B := D.B
  J := D.J
  L := D.L
  B_swap := D.B_swap
  J_sq := D.J_sq
  L_sq := D.L_sq
  B_J := D.B_J
  B_L := D.B_L
  comm x := (D.JL x).trans (D.LJ x).symm
  pos x hx := by
    rw [D.hermitian,Complex.re_sum]
    simp only [Complex.mul_conj,Complex.ofReal_re]
    refine sum_pos' (fun i _ ↦ Complex.normSq_nonneg _) ?_
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩

theorem K_eq (x : Vec I) : Regular.K D.space x = D.K x := D.JL x

variable [DecidableEq I]
omit [Fintype I] in
theorem J_letter (i : I) : D.J (letter i) = D.j i • letter (D.bar i) := by
  funext y
  obtain ⟨k,rfl⟩ := D.bar.surjective y
  by_cases h : k = i <;> simp [D.J_bar,letter_apply,h]

omit [Fintype I] in
theorem K_letter (i : I) : D.K (letter i) = D.k i • letter (D.pair i) := by
  funext y
  obtain ⟨k,rfl⟩ := D.pair.surjective y
  by_cases h : k = i <;> simp [D.K_pair,letter_apply,h]

omit [Fintype I] in
theorem L_letter (i : I) :
    D.L (letter i) = (D.ε*D.d*D.j (D.pair i)*D.k i) • letter (D.pair (D.bar i)) := by
  rw [D.L_apply,D.K_letter,map_smulₛₗ,D.J_letter,D.k_conj,D.commute,smul_smul,smul_smul,
    mul_right_comm]

theorem B_letter (i : I) (x : Vec I) : D.B (letter i) x = D.d * D.k i * x (D.pair i) := by
  simp [D.B_apply,letter_apply]

theorem unit (i j : I) : D.space.h (letter i) (letter j) = if i = j then 1 else 0 := by
  change D.B (D.L _) (D.J _) = _
  rw [D.hermitian]
  simp [letter_apply,eq_comm]
end Data

end BMSZ.Counting.RealMatrix.Standard
