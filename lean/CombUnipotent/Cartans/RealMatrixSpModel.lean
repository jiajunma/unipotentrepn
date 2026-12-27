import CombUnipotent.Cartans.RealMatrixSpSigns

/-! # The three families of standard matrix models -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

namespace Signs
variable (U : Signs)

theorem j_bar (h : A → U.ε*U.d=1) (x : LinesOf t s r A) :
    U.j (bar t s r A x) = U.ε * U.d * U.j x := by
  rcases x with ⟨⟨i,b⟩ | (p|a),w⟩
  · cases b <;> cases w <;> simp [bar,onLines_apply,realAction,complexPair,j,k,
      mul_assoc,U.d_sq] <;>
      rcases mul_self_eq_one_iff.mp U.ε_sq with he | he <;>
      rcases mul_self_eq_one_iff.mp U.d_sq with hd | hd <;> norm_num [he,hd]
  · cases w <;> simp [bar,onLines_apply,realAction,compact,j] <;>
      rcases mul_self_eq_one_iff.mp U.ε_sq with he | he <;>
      rcases mul_self_eq_one_iff.mp U.d_sq with hd | hd <;> norm_num [he,hd]
  · simp [bar,onLines_apply,realAction,j,h a]

theorem jk (x : LinesOf t s r A) :
    U.k x * U.j (Paired.swap _ x) = conj (U.j x) * U.k (bar t s r A x) := by
  rcases mul_self_eq_one_iff.mp U.ε_sq with he | he <;>
    rcases mul_self_eq_one_iff.mp U.d_sq with hd | hd <;>
    rcases x with ⟨⟨i,b⟩ | ((u|v)|a),w⟩ <;>
    simp [j,k,phase,he,hd,bar,onLines_apply,realAction,compact,complexPair] <;>
    split_ifs <;> simp_all

def model (t s r : ℕ) (A : Type) (h : A → U.ε*U.d=1) :
    Data (LinesOf t s r A) where
  ε := U.ε
  d := U.d
  ε_sq := U.ε_sq
  d_sq := U.d_sq
  pair := Paired.swap _
  bar := Lines.bar _ _ _ _
  pair_sq := by rintro ⟨a,b⟩; simp
  bar_sq := Lines.bar_sq
  commute := bar_pair
  j := U.j
  k := U.k
  j_bar := U.j_bar h
  j_unit := U.j_unit
  k_sq := U.k_sq
  k_pair := U.k_pair
  jk := U.jk

def realSympl (t k : ℕ) (A : Type) : Data (LinesOf t k 0 A) :=
  sp.model t k 0 A (fun _ ↦ by norm_num [sp])

def quatSympl (t s r : ℕ) : Data (LinesOf t s r (Fin 0)) :=
  qsp.model t s r (Fin 0) Fin.elim0

def quatOrth (t k : ℕ) : Data (LinesOf t k 0 (Fin 0)) :=
  qso.model t k 0 (Fin 0) Fin.elim0

end Signs

end BMSZ.Counting.RealMatrix.Standard
