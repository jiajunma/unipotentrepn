import CombUnipotent.Cartans.RealMatrixSpTheta
import CombUnipotent.Cartans.RealMatrixImaginary

/-! # The grade of an imaginary pair and of each compact line -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard.Chart
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Imaginary Sum
open CartanB.Langlands.Chamber (Plane plane)
variable {t s r : ℕ} {A : Type} [DecidableEq A] (B : Chart t s r A)

theorem graded_member (j : Fin t) (b c : Bool) :
    ∃ a : ℂ, B.data.L (letter (member j b c)) = a • letter (member j (!b) c) := by
  rw [B.data.L_letter]
  refine ⟨_,congrArg (_ • ·) ?_⟩
  apply congrArg letter
  change Paired.swap _ (Lines.bar t s r A (member j b c)) = _
  cases b <;> cases c <;>
    norm_num [member,Lines.bar,Lines.onLines_apply,Lines.realAction,Lines.complexPair]

theorem graded_circle (i : Plane s r) (b : Bool) :
    B.data.L (letter (circle i b)) =
      (B.phase i * if b then B.d else 1) • letter (circle i b) := by
  have h : B.data.pair (B.data.bar (circle i b)) = circle i b := by
    change Paired.swap _ (Lines.bar t s r A (circle i b)) = _
    cases b <;> norm_num [circle,plane,Lines.bar,Lines.onLines_apply,Lines.realAction,Lines.compact]
  rw [B.data.L_letter,h]
  congr 1
  rcases mul_self_eq_one_iff.mp B.ε_sq with he|he <;>
    rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd <;>
    cases b <;> simp [data,Signs.model,Signs.j,Signs.k,circle,plane,he,hd]

variable [Fintype A]

theorem theta_member (j : Fin t) (b : Bool) :
    B.space.theta (B.data.generator (member j false b) (member j true b)) =
      (-B.ε * B.d) • B.data.generator (member j false b) (member j true b) := by
  obtain ⟨a,ha⟩ := B.graded_member j false b
  obtain ⟨c,hc⟩ := B.graded_member j true b
  exact B.data.exchange ha hc

end BMSZ.Counting.RealMatrix.Standard.Chart
