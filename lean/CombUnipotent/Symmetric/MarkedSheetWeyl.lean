import CombUnipotent.Symmetric.MarkedStandardWeyl
import CombUnipotent.Symmetric.MarkedSheetTransport

/-! # Real Weyl groups on both signature sheets and their imaginary characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.UnitaryFrame
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature Subgroup

variable {n : ℕ} {g : GroupLabel} {x : Marked n} {B : Basis (Fin n) ℂ (V g)}
  (hb : x.UnitaryFrame (signatureSpace g) B)

include hb in
theorem sheet_separates : Separates B (Sheet.linear g) := by
  apply separates_of_torus (x := x) (u := true)
  intro z
  obtain ⟨k, hk⟩ := action_onto g (hb.unitaryEquiv z).val
  exact ⟨k, congrArg Subtype.val hk⟩

theorem sheet_image : hb.sheet_separates.normalizerAction.range = hb.signed.stab := by
  apply SetLike.ext
  intro σ
  exact (hb.sheet_separates.image_iff σ).trans
    ((sheet_transport_iff hb hb σ).trans MulAction.mem_stabilizer_iff.symm)

def sheet_weyl : RealWeyl (Sheet.Lines B) ≃* hb.signed.stab :=
  hb.sheet_separates.quotientEquiv hb.sheet_image

theorem sheet_weyl_apply (k : Subgroup.normalizer (Sheet.Lines B : Set (group g))) :
    Carries B B (hb.sheet_weyl (QuotientGroup.mk k)).val (Sheet.linear g k.val) :=
  hb.sheet_separates.quotient_carries hb.sheet_image k

theorem sheet_weyl_sign (k : RealWeyl (Sheet.Lines B)) :
    (x.imaginaryCharacter true (inclusion hb.signed.stab_le (hb.sheet_weyl k)) : ℂ) =
      hb.signed.imSign true (hb.sheet_weyl k) :=
  hb.signed.sign_restrict true _

end BMSZ.Counting.Symmetric.Marked.UnitaryFrame
