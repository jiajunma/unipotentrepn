import CombUnipotent.Howe.JointTensor
import CombUnipotent.Theory.JAMSCharacter

/-!
# Adapted coordinates for the common polynomial model

We use the antidiagonal matrices of (2.1) on both spaces.
The active orthogonal labels come first. For the symplectic factor
take the second half in increasing order and its dual in reverse
order. This keeps the same upper triangular matrices on both sides.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}
open BMSZ.Theory.Paper.JAMS
variable {m n : ℕ}

def first (i : Fin (m / 2)) : Fin m := ⟨i.val, by omega⟩

def last (i : Fin (n / 2)) : Fin n := ⟨n / 2 + i.val, by omega⟩

theorem first_injective : Function.Injective (@first m) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val m) h)

theorem last_injective : Function.Injective (@last n) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

structure Adaptation (P : ClassicalSpace V) (m : ℕ) (f : Family) where
  b : (Fin m → ℂ) ≃ₗ[ℂ] V
  gram : ∀ i j, P.B (b (Pi.single i 1)) (b (Pi.single j 1)) = f.gram m i j

abbrev Orthogonal (P : ClassicalSpace V) (m : ℕ) := Adaptation P m .orthogonal
abbrev Symplectic (Q : ClassicalSpace W) (n : ℕ) := Adaptation Q n .symplectic

namespace Adaptation

variable {f : Family} (b : Adaptation P m f)

def v (i : Fin m) := b.b (Pi.single i 1)
def w (i : Fin m) := b.v i.rev

theorem form (i j : Fin m) : P.B (b.v i) (b.v j) = f.gram m i j := b.gram i j

include b in
theorem dim : finrank ℂ V = m := by
  rw [← b.b.finrank_eq,finrank_pi,Fintype.card_fin]

variable (o : Orthogonal P m) (s : Symplectic Q n)

theorem dual (i j : Fin m) : P.B (o.w i) (o.v j) = if i = j then 1 else 0 := by
  simp only [w,form,Family.gram,Matrix.of_apply,Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem iso_v (i j : Fin (m/2)) : P.B (o.v (first i)) (o.v (first j)) = 0 := by
  simp only [form,Family.gram,Matrix.of_apply,first]
  rw [ite_eq_right (by omega)]

theorem iso_w (i j : Fin (m/2)) : P.B (o.w (first i)) (o.w (first j)) = 0 := by
  simp only [w,form,Family.gram,Matrix.of_apply,Fin.val_rev,first]
  rw [ite_eq_right (by omega)]

def p (i : Fin (n/2)) := s.v (last i)
def q (i : Fin (n/2)) := s.w (last i)

theorem qp (hn : Even n) (i j : Fin (n/2)) :
    Q.B (s.q i) (s.p j) = if i = j then 1 else 0 := by
  obtain ⟨k,hk⟩ := hn
  simp only [q,p,w,form,Family.gram,Matrix.of_apply,Fin.val_rev,last]
  split_ifs <;> first | rfl | omega

theorem pp (hn : Even n) (i j : Fin (n/2)) : Q.B (s.p i) (s.p j) = 0 := by
  obtain ⟨k,hk⟩ := hn
  simp only [p,form,Family.gram,Matrix.of_apply,last]
  rw [ite_eq_right (by omega)]

theorem qq (hn : Even n) (i j : Fin (n/2)) : Q.B (s.q i) (s.q j) = 0 := by
  obtain ⟨k,hk⟩ := hn
  simp only [q,w,form,Family.gram,Matrix.of_apply,Fin.val_rev,last]
  rw [ite_eq_right (by omega)]

end Adaptation

end BMSZ.Howe.JointTest
