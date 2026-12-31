import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketClassMem

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- An actual legal column has an allowed class. -/
theorem tail_label_mem (t : Tails m r u) :
    tailClass t.val.val ∈ classes r u := by
  classical
  rw [mem_classes]
  have hR : Range (tailClass t.val.val) t.val.val.tailExp :=
    ((mem_tailD _ _ _).mp (column_spec t.val)).2
  rw [t.property.1] at hR
  refine ⟨hR, ?_⟩
  intro hr
  have hsc : HasSC (tailClass t.val.val) t.val.val.tailExp :=
    (column_hasTail t.val).hasSC.mpr (t.property.2 hr)
  rw [t.property.1] at hsc
  exact hsc

end BMSZ.AC.PacketDescent
