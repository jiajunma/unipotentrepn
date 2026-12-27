import CombUnipotent.Cartans.RealMatrixNormalForm

/-! # The changes of paired basis preserve the positive form -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I J : Type} {D : FormData I} {E : FormData J}

namespace Coordinates
def unitary (A : Coordinates D E) := ∀ j, A.c j * conj (A.c j) = 1

theorem h [Fintype I] [Fintype J] (A : Coordinates D E) (ha : A.unitary) (x y : Vec I) :
    E.space.h (A.linear x) (A.linear y) = D.space.h x y := by
  change E.B (E.L _) (E.J _) = D.B (D.L _) (D.J _)
  rw [E.hermitian,D.hermitian,← Equiv.sum_comp A.index (fun i ↦ x i * conj (y i))]
  apply sum_congr rfl
  intro j _
  rw [linear_apply,linear_apply,map_mul,mul_mul_mul_comm,ha j,one_mul]

end Coordinates

namespace Parts
variable [LinearOrder I] (P : Parts D)

theorem scalar_norm (x : P.Index) : P.scalar x * conj (P.scalar x) = 1 := by
  have hu (i : I) := phase_norm (D.j_sq i)
  rcases x with ⟨⟨n,_|_⟩|(k|u),_|_⟩ <;>
    simp [scalar,D.b_conj,D.j_conj,D.b_sq,D.j_sq,hu]
  · rw [mul_mul_mul_comm,D.b_sq,D.j_sq,one_mul]
  · rw [mul_mul_mul_comm,D.b_sq,one_mul,mul_comm,phase_norm (D.j_sq _)]

theorem unitary_even (h : ∀ i, D.partner i ≠ i) : (P.normalize h).unitary := P.scalar_norm

theorem unitary_odd {i₀ : I} (h₀ : D.partner i₀ = i₀) (hu : ∀ i, D.partner i = i → i = i₀) :
    (P.normalizeOdd h₀ hu).unitary := by
  rintro (x|u)
  · exact P.scalar_norm x
  · exact phase_norm (D.j_sq _)
end Parts

end BMSZ.Counting.RealMatrix.Change
