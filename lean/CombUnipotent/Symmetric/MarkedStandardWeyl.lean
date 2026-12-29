import CombUnipotent.Symmetric.MarkedNormalizer
import CombUnipotent.Symmetric.MarkedConjugate
import CombUnipotent.Symmetric.MarkedSignUnits

/-! # Real Weyl groups of the linear and unitary standard spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame Subgroup

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B : Basis (Fin n) ℂ V} {x : Marked n}

namespace LinearFrame

variable {q : Bool} {X : LinearData q V} (hb : x.LinearFrame X B)

include hb in
theorem separates : Separates B X.group.subtype :=
  separates_of_torus (x := x) (u := false) fun z ↦ ⟨(hb.linearEquiv z).val, rfl⟩

theorem image : hb.separates.normalizerAction.range = x.bare.stab := by
  apply SetLike.ext
  intro σ
  exact (hb.separates.image_iff σ).trans
    ((linear_transport_iff hb hb σ).trans (x.mem_bare σ).symm)

def linear_weyl : RealWeyl (lineGroup B X.group.subtype) ≃* x.bare.stab :=
  hb.separates.quotientEquiv hb.image

theorem linear_weyl_apply (g : Subgroup.normalizer (lineGroup B X.group.subtype : Set X.group)) :
    Carries B B (hb.linear_weyl (QuotientGroup.mk g)).val g.val.val :=
  hb.separates.quotient_carries hb.image g

theorem linear_weyl_sign (g : RealWeyl (lineGroup B X.group.subtype)) :
    (x.imaginaryCharacter false (hb.linear_weyl g) : ℂ) = x.bare.imSign false (hb.linear_weyl g) :=
  rfl

end LinearFrame

namespace UnitaryFrame

variable {X : UnitaryData V} (hb : x.UnitaryFrame X B)

include hb in
theorem separates : Separates B X.group.subtype :=
  separates_of_torus (x := x) (u := true) fun z ↦ ⟨(hb.unitaryEquiv z).val, rfl⟩

theorem image : hb.separates.normalizerAction.range = hb.signed.stab := by
  apply SetLike.ext
  intro σ
  exact (hb.separates.image_iff σ).trans
    ((unitary_transport_iff hb hb σ).trans MulAction.mem_stabilizer_iff.symm)

def unitary_weyl : RealWeyl (lineGroup B X.group.subtype) ≃* hb.signed.stab :=
  hb.separates.quotientEquiv hb.image

theorem unitary_weyl_apply (g : Subgroup.normalizer (lineGroup B X.group.subtype : Set X.group)) :
    Carries B B (hb.unitary_weyl (QuotientGroup.mk g)).val g.val.val :=
  hb.separates.quotient_carries hb.image g

theorem unitary_weyl_sign (g : RealWeyl (lineGroup B X.group.subtype)) :
    (x.imaginaryCharacter true (inclusion hb.signed.stab_le (hb.unitary_weyl g)) : ℂ) =
      hb.signed.imSign true (hb.unitary_weyl g) :=
  hb.signed.sign_restrict true _

end UnitaryFrame

end BMSZ.Counting.Symmetric.Marked
