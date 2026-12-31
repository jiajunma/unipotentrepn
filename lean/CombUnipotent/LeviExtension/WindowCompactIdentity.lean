import CombUnipotent.LeviExtension.VectorMean

/-! # Idempotence makes the range projection the identity on the range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (P : End ℂ V)

/-- Idempotence makes the range projection the identity on the range. -/
theorem window_compact_identity (hi : ∀ x, P (P x) = P x) : ∀ x : LinearMap.range P, P.rangeRestrict ((LinearMap.range P).subtype x) = x := by
  intro x
  apply Subtype.ext
  obtain ⟨y, hy⟩ := x.property
  change P x.val = x.val
  rw [← hy]
  exact hi y

end BMSZ.Theory.LeviExtension.CompactBase
