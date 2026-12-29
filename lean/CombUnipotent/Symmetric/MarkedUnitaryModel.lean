import CombUnipotent.Symmetric.MarkedHermitianSigns
import CombUnipotent.CountingProof.UnitarySpace

/-! # A hyperbolic basis and the remaining signed axes in the signature space -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Hyperbolic
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature Sum
open scoped ComplexConjugate

variable {n : ℕ} (p : Profile n)

abbrev label : GroupLabel := (false, p.signature)

abbrev space := signatureSpace (label p)

def pos (i : Fin p.t ⊕ Fin p.d) : V (label p) :=
  Pi.single (inl (finSumFinEquiv i)) 1

def neg (i : Fin p.t ⊕ Fin p.c) : V (label p) :=
  Pi.single (inr (finSumFinEquiv i)) 1

theorem gram_axis (g : GroupLabel) (i j : Axis g) :
    Q g (Pi.single i 1) (Pi.single j 1) = if i = j then Covariant.sign i else 0 := by
  rw [Q, Finset.sum_eq_single i]
  · by_cases he : i = j <;> simp [he]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

theorem pos_pos (i j : Fin p.t ⊕ Fin p.d) :
    (space p).form.B (pos p i) (pos p j) = if i = j then 1 else 0 := by
  change Q (label p) _ _ = _
  unfold pos
  rw [gram_axis]
  split
  · rename_i he
    have h : i = j := finSumFinEquiv.injective (Sum.inl.inj he)
    rw [ite_eq_left h] <;> rfl
  · rename_i he
    have h : i ≠ j := fun hh ↦ he (by rw [hh])
    rw [ite_eq_right h]

theorem neg_neg (i j : Fin p.t ⊕ Fin p.c) :
    (space p).form.B (neg p i) (neg p j) = if i = j then -1 else 0 := by
  change Q (label p) _ _ = _
  unfold neg
  rw [gram_axis]
  split
  · rename_i he
    have h : i = j := finSumFinEquiv.injective (Sum.inr.inj he)
    rw [ite_eq_left h] <;> rfl
  · rename_i he
    have h : i ≠ j := fun hh ↦ he (by rw [hh])
    rw [ite_eq_right h]

theorem pos_neg (i : Fin p.t ⊕ Fin p.d) (j : Fin p.t ⊕ Fin p.c) :
    (space p).form.B (pos p i) (neg p j) = 0 := by
  change Q (label p) _ _ = _
  simp [pos, neg, gram_axis]

theorem neg_pos (i : Fin p.t ⊕ Fin p.c) (j : Fin p.t ⊕ Fin p.d) :
    (space p).form.B (neg p i) (pos p j) = 0 :=
  (space p).form.swap_zero (pos_neg p j i)

def vector : Slots p → V (label p)
  | .inl (.inl (i, false)) => pos p (.inl i) + neg p (.inl i)
  | .inl (.inl (i, true)) => pos p (.inl i) + (-1 : ℂ) • neg p (.inl i)
  | .inl (.inr j) => neg p (.inr j)
  | .inr k => pos p (.inr k)

def entry : Slots p → ℂ
  | .inl (.inl _) => 2
  | .inl (.inr _) => -1
  | .inr _ => 1

theorem entry_ne (a : Slots p) : entry p a ≠ 0 := by
  rcases a with ((⟨i, b⟩|j)|k) <;> norm_num [entry]

theorem gram (a b : Slots p) :
    (space p).form.B (vector p a) (vector p b) = if a = other b then entry p a else 0 := by
  rcases a with ((⟨i, _|_⟩|j)|k) <;> rcases b with ((⟨l, _|_⟩|m)|r) <;>
    simp only [vector, (space p).form.add, (space p).form.add_right,
      (space p).form.smul, (space p).form.smul_right, pos_pos, neg_neg, pos_neg, neg_pos] <;>
    simp [other, entry] <;> split_ifs <;> norm_num at *

theorem positive (a : Slots p) :
    0 < (space p).form.val (vector p a) ↔ a.isRight = true := by
  rw [Hermitian.val, gram]
  rcases a with ((⟨i, _|_⟩|j)|k) <;> norm_num [other, entry]

end BMSZ.Counting.Symmetric.Marked.Hyperbolic
