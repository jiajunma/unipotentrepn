import CombUnipotent.Annihilator.WallTransport
import CombUnipotent.Annihilator.WallExchange

/-! # Point stabilizers in the original permutation group
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WallSystem
open scoped Classical

variable {X I : Type*} (S : WallSystem X I)

theorem zero_walls_le (z : X) :
  Subgroup.closure (S.act '' {a | S.val a z = 0}) ≤ S.group := by
  rw [Subgroup.closure_le]
  rintro _ ⟨a, _, rfl⟩
  exact S.act_mem a

end BMSZ.Counting.Continuation.AV.WallSystem
