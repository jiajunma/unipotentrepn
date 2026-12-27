import CombUnipotent.Theory.FineMatrix

/-! # The split signs as a one-row painting in Counting (9.3) -/

noncomputable section

namespace BMSZ.Theory.FineCartan
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece)
open Counting Counting.BlockSigns TypeA FineMatrix
open scoped Classical

variable {n : ℕ}

/-- Composition into singleton blocks for the minimal parabolic. -/
def ones (n : ℕ) : DualPart := List.replicate n 1

theorem sorted (n : ℕ) : (ones n).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (.inr le_rfl))

theorem len (n : ℕ) : (ones n).length = n := List.length_replicate

theorem width (j : Fin (ones n).length) : (ones n).get j = 1 := by
  exact List.getElem_replicate j.isLt

theorem single (j : Fin (ones n).length) : Subsingleton (Piece (ones n) j) := by
  unfold Piece
  rw [width]
  infer_instance

/-- The actual numbering of the singleton blocks. -/
def index (n : ℕ) : Fin n ≃ Slots (ones n) :=
  (finCongr (len n).symm).trans {
    toFun j := ⟨j,⟨0,by rw [width]; exact Nat.zero_lt_one⟩⟩
    invFun i := i.1
    left_inv _ := rfl
    right_inv := by
      rintro ⟨j,i⟩
      exact congrArg (Sigma.mk j) ((single j).elim _ _) }

theorem index_val (t : Slots (ones n)) : ((index n).symm t).val = t.1.val := rfl

theorem row (n j : ℕ) : (diagram (ones n) (sorted n)).colLen j = if j < n then 1 else 0 := by
  rw [column_diagram,ones,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

/-- Retain the first $\ell$ singleton columns when erasing the d's. -/
def strip (n l : ℕ) : Strip (diagram (ones n) (sorted n)) := by
  refine ⟨diagram (ones (min l n)) (sorted _),fun j ↦ ?_⟩
  rw [row,row]
  split_ifs <;> omega

/-- Trivial characters precede sign characters. -/
def paint (n l : ℕ) : AR (diagram (ones n) (sorted n)) := (strip n l).paint

theorem sign (l : ℕ) (j : Fin (ones n).length) :
    (paint n l).sign j.val = decide (l ≤ j.val) := by
  have hj : j.val < n := lt_of_lt_of_eq j.isLt (len n)
  rw [Bool.eq_iff_iff,AR.sign_iff,paint,Strip.erase_paint]
  change (diagram _ _).colLen j.val < (diagram _ _).colLen j.val ↔ _
  rw [row,row,decide_eq_true_eq]
  split_ifs <;> omega

variable {xs : DualPart} {s : Analysis.Kind}

/-- The very same $\ell$ as in the ordered Cartan parameter of p. 62. -/
def rank (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :=
  trivialRank (bad xs s).get (labels h a)

theorem ordered_sign (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (t : Slots (ones (nb xs s))) :
    (splitParam h a).δ ((index _).symm t) = (paint (nb xs s) (rank h a)).sign t.1 := by
  rw [split_δ,index_val,sign]
  rfl

end BMSZ.Theory.FineCartan
