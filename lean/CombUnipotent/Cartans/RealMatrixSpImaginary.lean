import CombUnipotent.Cartans.RealMatrixSpRootLines

/-! # The compact imaginary roots on the original symplectic and quaternionic charts -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard.Chart
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Imaginary Sum
open CartanB.Langlands.Chamber (Plane plane)
variable {t s r : ℕ} {A : Type} [DecidableEq A] (B : Chart t s r A)

variable [Fintype A]

theorem pair_grade (j : Fin t) (b : Bool) :
    (B.data.generator (member j false b) (member j true b) ∈ B.space.k ↔ B.ε * B.d = -1) ∧
    (B.data.generator (member j false b) (member j true b) ∈ B.space.p ↔ B.ε * B.d ≠ -1) := by
  apply B.data.grade (.inl (by simp [member]))
  rw [B.theta_member]
  congr 1
  rcases mul_self_eq_one_iff.mp B.ε_sq with he|he <;>
    rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd <;> norm_num [he,hd]

def compactPair (i j : Plane s r) (b c : Bool) : Prop :=
  if B.d = 1 then i.isRight = j.isRight else b ≠ c

theorem circle_grade (i j : Plane s r) (b c : Bool) (h : i ≠ j ∨ B.ε = -1) :
    (B.data.generator (circle i b) (circle j c) ∈ B.space.k ↔ B.compactPair i j b c) ∧
    (B.data.generator (circle i b) (circle j c) ∈ B.space.p ↔ ¬B.compactPair i j b c) := by
  apply B.data.grade (h.imp_left (fun hn ↦ by simp [circle,plane,hn]))
  rw [Data.generator,B.data.tensor_theta,B.graded_circle,B.graded_circle,B.data.tensor_smul]
  congr 1
  rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd
  · cases i <;> cases j <;> simp [compactPair,Signs.phase,hd]
  · cases b <;> cases c <;> norm_num [compactPair,Signs.phase,hd,Complex.I_mul_I]

end BMSZ.Counting.RealMatrix.Standard.Chart
