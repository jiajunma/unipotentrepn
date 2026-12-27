import CombUnipotent.Cartans.RealMatrixBlocks

/-! # Normalization of the bilinear and conjugation signs on all paired blocks -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change.Parts
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I : Type} [LinearOrder I] {D : FormData I} (P : Parts D)

def phase (j : ℂ) : ℂ := if j = 1 then 1 else Complex.I

theorem phase_sq {j : ℂ} (h : j*j=1) : phase j * phase j = j := by
  rcases mul_self_eq_one_iff.mp h with rfl|rfl <;> norm_num [phase,Complex.I_mul_I]

theorem phase_conj {j : ℂ} (h : j*j=1) : conj (phase j) = phase j * j := by
  rcases mul_self_eq_one_iff.mp h with rfl|rfl <;> norm_num [phase]

theorem phase_norm {j : ℂ} (h : j*j=1) : phase j * conj (phase j) = 1 := by
  rw [phase_conj h,← mul_assoc,phase_sq h,h]

/-- Scalars on the new weight lines, indexed by one representative of
each block. The split block may require multiplication by i. -/
def scalar : P.Index → ℂ
  | (inl (_,false),false) => 1
  | (inl (n,false),true) => D.b (P.baseLine (inl n))
  | (inl (n,true),true) => D.j (P.baseLine (inl n))
  | (inl (n,true),false) => D.b (P.baseLine (inl n)) * D.j (P.baseLine (inl n))
  | (inr (inl _),false) => 1
  | (inr (inl k),true) => D.b (P.baseLine (inr (inl k)))
  | (inr (inr u),false) => phase (D.j (P.baseLine (inr (inr u))))
  | (inr (inr u),true) =>
      D.b (P.baseLine (inr (inr u))) * conj (phase (D.j (P.baseLine (inr (inr u)))))

theorem gram (x : P.Index) : 1 * P.scalar x * P.scalar (Paired.swap _ x) = D.b (P.index x) := by
  rcases x with ⟨⟨n,_|_⟩|(k|u),_|_⟩ <;>
    simp [scalar,index,key,side,step,grade_apply,D.b_partner,D.b_real]
  · rw [mul_assoc,D.j_sq,mul_one]
  · rw [mul_left_comm,D.j_sq,mul_one]
  · rw [mul_left_comm,phase_norm (D.j_sq _),mul_one]
  · rw [mul_assoc,mul_comm (conj _),phase_norm (D.j_sq _),mul_one]

theorem coeff_compact (k : Fin P.s ⊕ Fin P.r) (b : Bool) :
    coeff (t := P.t) (K := Fin P.a) (inr (inl k),b) =
      D.b (P.baseLine (inr (inl k))) * D.j (P.baseLine (inr (inl k))) :=
  (P.sign k).symm

theorem conjugation (x : P.Index) :
    coeff x * conj (P.scalar (bar P.t P.s P.r (Fin P.a) x)) =
      P.scalar x * D.j (P.index x) := by
  rcases x with ⟨⟨n,_|_⟩|(k|u),_|_⟩ <;>
    norm_num [scalar,index,key,side,step,bar,onLines_apply,realAction,complexPair,Lines.compact,
      grade_apply,D.j_partner,D.j_real,D.j_conj,D.b_conj,coeff_compact,
      show ∀ n b, coeff (t := P.t) (s := P.s) (r := P.r) (K := Fin P.a) (inl n,b) = 1
        from fun _ _ ↦ rfl,
      show ∀ u b, coeff (t := P.t) (s := P.s) (r := P.r) (K := Fin P.a) (inr (inr u),b) = 1
        from fun _ _ ↦ rfl]
  · rw [mul_assoc,D.j_sq,mul_one]
  · rw [D.j_sq]
  · rw [mul_right_comm,D.b_sq,one_mul]
  · exact phase_conj (D.j_sq _)
  · rw [phase_conj (D.j_sq _),mul_assoc,mul_assoc,D.j_sq,mul_one]

end BMSZ.Counting.RealMatrix.Change.Parts
