import CombUnipotent.LeviExtension.PencilDoubleEntry
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The moment-descent entry is bounded by kappa -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}

/-- The moment-descent entry is bounded by kappa. -/
theorem pencil_double_range (h : Good s xs n) (hp : Partition (orthogonal s) xs) (ho : orthogonal s ∨ quaternionic s) : first (momentDescent xs n) ≤ kappa s xs.sum n := by
  have hn : n = xs.tail.sum := h.naive ho
  have E : first (momentDescent xs n) = second xs := by
    rw [pencil_double_entry]
    omega
  by_cases hq : quaternionic s
  · have hk : kappa s xs.sum n = first xs := by
      simp [h.kappa_eq, hq]
    rw [E, hk]
    exact second_le_first hp.sorted
  · have orth : orthogonal s := ho.resolve_right hq
    have hk : kappa s xs.sum n = first xs - 1 := by
      simp [h.kappa_eq, hq, orth]
    rw [E, hk]
    have hlt := h.ortho hq orth
    omega

end BMSZ.Theory.LeviExtension.Effective
