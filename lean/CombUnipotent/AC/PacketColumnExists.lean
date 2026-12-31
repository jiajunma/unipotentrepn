import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketClassMem

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- Every allowed class is realized by a column. -/
theorem tail_label_surjective (hu : u.1 + u.2 = 2 * (m + 1)) (c : TailClass) (hc : c ∈ classes r u) :
    ∃ t : Tails m r u, tailClass t.val.val = c := by
  classical
  obtain ⟨hrange, hrest⟩ := (mem_classes c).mp hc
  obtain ⟨t, htc, htu⟩ := column_exists ((mem_tailD c u (m + 1)).mpr ⟨hu, hrange⟩)
  refine ⟨⟨t, htu, ?_⟩, htc⟩
  intro hr
  apply (column_hasTail t).hasSC.mp
  rw [htc, htu]
  exact hrest hr

end BMSZ.AC.PacketDescent
