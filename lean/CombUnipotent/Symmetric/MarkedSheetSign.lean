import CombUnipotent.Symmetric.MarkedSheetCross

/-! # Stabilizer and pullback character for the unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open MulAction Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {g : GroupLabel} {w : Fin n → ℤ} (P : SheetParameter g w)

theorem unnumber : P.frame.signed = P.order⁻¹ • P.tag :=
  P.marks.trans (inv_smul_smul P.order P.x).symm

/-- Every real Weyl element preserves the Hermitian signs on the single lines. -/
def realEquiv : P.tag.stab ≃* RealWeyl P.triple.H :=
  (stabilizerEquivStabilizer P.unnumber).trans P.frame.sheet_weyl.symm

theorem realEquiv_image (k : P.tag.stab) :
    P.frame.sheet_weyl (P.realEquiv k) = stabilizerEquivStabilizer P.unnumber k :=
  P.frame.sheet_weyl.apply_symm_apply _

theorem realEquiv_val (k : P.tag.stab) :
    (P.frame.sheet_weyl (P.realEquiv k)).val = P.order⁻¹ * k.val * P.order := by
  rw [P.realEquiv_image, stabilizerEquivStabilizer_apply, MulAut.conj_apply, inv_inv]

theorem realEquiv_carries (k : P.tag.stab) (l : Subgroup.normalizer (P.triple.H : Set (group g)))
    (hl : QuotientGroup.mk l = P.realEquiv k) :
    Carries P.B P.B (P.order⁻¹ * k.val * P.order) (Sheet.linear g l.val) := by
  rw [← P.realEquiv_val, ← hl]
  exact P.frame.sheet_weyl_apply l

theorem sign (k : P.tag.stab) :
    (P.x.imaginaryCharacter true (Subgroup.inclusion P.frame.signed.stab_le
      (P.frame.sheet_weyl (P.realEquiv k))) : ℂ) = P.tag.imSign true k := by
  rw [P.realEquiv_image]
  exact P.tag.pullback_character true P.unnumber k

end BMSZ.Counting.Symmetric.Marked.SheetParameter
