import CombUnipotent.Theory.SplitMap

/-! # The bad factor of Counting (6.19) as its own dual orbit -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands.BadGroup
variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))

/-- The bad factor for C has type D, including the quaternionic analogue. -/
def kind : Kind → Kind
  | .C => .D
  | .Cstar => .Dstar
  | s => s

def rows (xs : DualPart) (s : Kind) := glRaw [] (bad xs s)

def sign (xs : DualPart) (s : Kind) : Signs :=
  (nb xs s, nb xs s + if s = .B then 1 else 0)

theorem parity (s : Kind) : badParity (root (kind s)) = badParity (root s) := by
  cases s <;> rfl

theorem quat (s : Kind) : quaternionic (kind s) = quaternionic s := by cases s <;> rfl

theorem doubled (xs : DualPart) (s : Kind) (k : ℕ) :
    (rows xs s).count k = 2 * (bad xs s).count k := by
  rw [rows,(glRaw_perm _ _).count_eq]
  simp [two_mul]

include h

theorem orbit : DualOrbit (rows xs s) (root (kind s)) := by
  refine ⟨glRaw_sorted _ _,glRaw_pos (by simp) (fun k hk ↦ (h.gl k hk).1),?_,?_⟩
  · have he : root (kind s) ≠ .C := by cases s <;> decide
    simp [rows,glRaw_sum,he]
  intro k _
  simp [doubled]

theorem blocks :
    good (rows xs s) (kind s) = [] ∧ bad (rows xs s) (kind s) = bad xs s := by
  have hu := orbit h
  apply unique_parity hu.sorted hu.bad (by decide) h.gl_sorted (by simp) _ rfl
  intro k hk
  have hp := (h.gl k hk).2
  have hd := badParity_add (root (kind s))
  rw [parity] at hd
  omega

theorem form : Form (rows xs s) (kind s) (sign xs s) := by
  constructor
  · have hm : (rows xs s).sum = 2 * nb xs s := by simp [rows,glRaw_sum,nb]
    cases s <;> simp [sign,kind,orbitDim,root,hm] <;> omega
  have he := nb_even h
  cases s <;> simp [RowOK,kind,sign,oddFree,quaternionic,bothEven] at he ⊢

theorem reduced_sign :
    reduced (rows xs s) (kind s) (sign xs s) = (0, if s = .B then 1 else 0) := by
  simp [reduced,TypeA.residual,sign,nb,(blocks h).2]

theorem relevant : Relevant (rows xs s) (kind s) (sign xs s) .I := by
  exact ⟨by simp [Fits,nb,sign,(blocks h).2],fun _ ↦ rfl⟩

end Langlands.BadGroup

end BMSZ.Theory
