import CombUnipotent.AC.PacketTails

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- The exponent and tail class determine the legal column. -/
theorem tail_label_injective {t v : Tails m r u} (h : tailClass t.val.val = tailClass v.val.val) : t = v := by
  apply Subtype.ext
  have ht := column_hasTail t.val
  have hl := (column_tail_info t.val).2.1
  have he := t.property.1.trans v.property.1.symm
  have hp := ht.perm_of_class (column_hasTail v.val) h he
  exact (tailColumn_eq ht hl t.val (List.Perm.refl _)).symm.trans
    (tailColumn_eq ht hl v.val hp)

end BMSZ.AC.PacketDescent
