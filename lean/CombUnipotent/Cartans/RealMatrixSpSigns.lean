import CombUnipotent.Cartans.RealMatrixSpFrame

/-! # Real and quaternionic signs in the sum convention -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

structure Signs where
  ε : ℂ
  d : ℂ
  ε_sq : ε * ε = 1
  d_sq : d * d = 1

namespace Signs

def sp : Signs := ⟨-1,-1,by norm_num,by norm_num⟩
def qsp : Signs := ⟨-1,1,by norm_num,by norm_num⟩
def qso : Signs := ⟨1,-1,by norm_num,by norm_num⟩

variable (U : Signs)

def phase (p : Fin s ⊕ Fin r) : ℂ :=
  if U.d = 1 then (if p.isRight then 1 else -1) else Complex.I

def k (x : LinesOf t s r A) : ℂ := if x.2 then U.ε else 1

def j (x : LinesOf t s r A) : ℂ :=
  match x.1 with
  | .inl (_,b) => (if b then U.d else 1) * U.k x
  | .inr (.inl p) => U.phase p * (if x.2 then U.ε*U.d else 1)
  | .inr (.inr _) => 1

theorem bar_pair (x : LinesOf t s r A) :
    bar t s r A (Paired.swap _ x) = Paired.swap _ (bar t s r A x) :=
  onLines_paired _ x

theorem k_sq (x : LinesOf t s r A) : U.k x * U.k x = 1 := by
  unfold k
  split <;> simp [U.ε_sq]

theorem k_pair (x : LinesOf t s r A) : U.k (Paired.swap _ x) = U.ε * U.k x := by
  rcases x with ⟨i,_|_⟩ <;> simp [k,U.ε_sq]

theorem j_unit (x : LinesOf t s r A) : U.j x * conj (U.j x) = 1 := by
  rcases mul_self_eq_one_iff.mp U.ε_sq with he | he <;>
    rcases mul_self_eq_one_iff.mp U.d_sq with hd | hd <;>
    rcases x with ⟨⟨i,b⟩ | ((u|v)|a),w⟩ <;>
    simp [j,k,phase,he,hd] <;> split_ifs <;> simp

end Signs

end BMSZ.Counting.RealMatrix.Standard
