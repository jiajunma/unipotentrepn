import CombUnipotent.AC.PacketTails

noncomputable section
namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

variable {m : ℕ} {r : Bool} {u : Exponent}

/-- The tail image condition in the three classes. -/
theorem mem_classes (c : TailClass) :
    c ∈ classes r u ↔ Range c u ∧ (r = true → HasSC c u) := by
  classical
  rw [classes, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    cases c <;> simp

end BMSZ.AC.PacketDescent
