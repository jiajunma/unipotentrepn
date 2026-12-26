import CombUnipotent.Specht.RestrictedM

/-! # The diagonal bad label and the unique contribution of a quaternionic bad block -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart Orbit
variable {xs : DualPart} {s : Kind}

abbrev DiagonalTerms (μ : YoungDiagram) (s : Kind) (i : Branch) :=
  Σ k : Sizes .absent (badRows s), Fin ((inducing .absent (badRows s) k).diagTest (Bad.half μ true) i)

theorem diagonal_input (h : DualOrbit xs (root s)) (ho : Bad.odd s = false) :
    Bad.half (badDiagram h) true = Bad.half (badDiagram h) false :=
  (Bad.even_half (Bad.uniform h.gl_sorted (Bad.valid_gl h)) ho).1

def diagonalEquiv (h : DualOrbit xs (root s)) (ho : Bad.odd s = false) (i : Branch) :
    DiagonalTerms (badDiagram h) s i ≃ BadTerms (badDiagram h) s :=
  Equiv.sigmaCongrRight fun k ↦ finCongr (by
    rw [Source.diag_test_eq,← diagonal_input h ho])

abbrev SingleBase (P Q : YoungDiagram) := Indices .absent .absent P Q

def oneBase (P : YoungDiagram) : SingleBase P P :=
  ⟨(P.card,(),()),⟨0,by
    change 0 < (Source.paired P.card).mult P P
    simp [Source.mult_paired]⟩⟩

theorem oneBase_unique (P : YoungDiagram) (x : SingleBase P P) : x = oneBase P := by
  obtain ⟨⟨t,⟨⟩,⟨⟩⟩,u⟩ := x
  have hu := u.isLt
  change u.val < (Source.paired t).mult P P at hu
  rw [Source.mult_paired] at hu
  have he : P.card = t := by split at hu <;> simp_all
  subst t
  simp only [ite_true,and_self] at hu
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply Fin.ext
  change u.val = 0
  omega

def oneBaseEquiv (P : YoungDiagram) : Unit ≃ SingleBase P P where
  toFun _ := oneBase P
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := (oneBase_unique P x).symm

def badStarEquiv (h : DualOrbit xs (root s)) (ho : Bad.odd s = false)
    (hr : badRows s = .absent) : Unit ≃ BadTerms (badDiagram h) s := by
  unfold BadTerms
  rw [hr,← diagonal_input h ho]
  exact oneBaseEquiv _

end BMSZ.Counting.Wreath
