import CombUnipotent.Cartans.SpTrace

/-! # The residual signature and the inactive symplectic rows -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Orbit Symbols Continuation DualPart DualPart.Weyl
variable {xs : DualPart} {s : Analysis.Kind} {w : Signs}

theorem rankB_eq (h : DualOrbit xs (root s)) : rankB xs s = nb xs s := by
  have he := left_rank h
  rw [left_eq] at he
  exact he.symm.trans (Bad.bad_rank h)

theorem rankG_eq (h : DualOrbit xs (root s)) :
    2 * rankG xs s + oddDimension (root s) =
      orbitDim (Counting.good xs s) (root s) := by
  let z := trivialSelection (Counting.good xs s) (root s)
  have hr := right_rank h z
  rw [← show (rightPair z).1.card + (rightPair z).2.card = rankG xs s from hr]
  exact shapes_dimension h.good z.property

/-- Both real symplectic groups have balanced signature, also after removing the bad part. -/
theorem balanced (h : DualOrbit xs (root s)) (hw : Form xs s w) (hs : s = .C ∨ s = .M) :
    Fits xs s w ∧ reduced xs s w = signature xs s := by
  have hd := form_split h hw
  rw [← rankG_eq h] at hd
  have he : w.1 = w.2 := by rcases hs with rfl|rfl <;> exact hw.allowed
  have ho : oddDimension (root s) = 0 := by rcases hs with rfl|rfl <;> rfl
  rw [ho] at hd
  refine ⟨⟨by omega,by omega⟩,Prod.ext ?_ ?_⟩
  · change w.1 - nb xs s = rankG xs s
    omega
  · change w.2 - nb xs s = rankG xs s
    omega

theorem inactive_C (h : DualOrbit xs (root .C)) (i : Branch)
    (k : SourceIndex .C w) (hb : (badSource .C k.1).rank ≠ rankB xs .C)
    (g : integralPair xs .C) : sources h i w k g = 0 := by
  change sourceTrace (Bpart xs .C) (badSource .C k.1) g.1 *
    sourceTrace (Gpart xs .C) (datum .C k.2.val) g.2 = 0
  have he : (Bpart xs .C).S.rank ≠ (badSource .C k.1).rank := Ne.symm hb
  rw [sourceTrace,dite_eq_right he]
  exact zero_mul _

theorem inactive_M (h : DualOrbit xs (root .M)) (i : Branch)
    (k : SourceIndex .M w) (hb : (badSource .M k.1).rank ≠ rankB xs .M)
    (g : integralPair xs .M) : sources h i w k g = 0 := by
  change sourceTrace (Bpart xs .M) (badSource .M k.1) g.1 *
    sourceTrace (Gpart xs .M) (datum .M k.2.val) g.2 = 0
  have he : (Bpart xs .M).S.rank ≠ (badSource .M k.1).rank := Ne.symm hb
  rw [sourceTrace,dite_eq_right he]
  exact zero_mul _

end BMSZ.Counting.CartanSp
