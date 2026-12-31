import CombUnipotent.LeviExtension.VectorMean

/-! # A nonzero fixed vector yields a nonzero element of the range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (P : End ℂ V)

/-- A nonzero fixed vector yields a nonzero element of the range. -/
theorem window_compact_point (x : V) (hx : x ≠ 0) (hp : P x = x) : Nontrivial (LinearMap.range P) := by
  have hPx : P x ≠ 0 := by
    intro h
    exact hx (hp.symm.trans h)
  have hne : P.rangeRestrict x ≠ (0 : LinearMap.range P) := by
    intro h
    apply hPx
    simpa using congrArg (LinearMap.range P).subtype h
  exact ⟨⟨P.rangeRestrict x, 0, hne⟩⟩

end BMSZ.Theory.LeviExtension.CompactBase
