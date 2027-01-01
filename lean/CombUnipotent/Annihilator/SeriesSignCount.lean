import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- The number of signs is nonzero as a complex number. -/
theorem cube_count (ι : Type) [Fintype ι] [DecidableEq ι] : (Fintype.card (ι → Bool) : ℂ) ≠ 0 := by
  classical
  letI : Nonempty (ι → Bool) := ⟨fun _ => false⟩
  exact_mod_cast Fintype.card_ne_zero

end BMSZ.Counting.Continuation.AV.Packet
