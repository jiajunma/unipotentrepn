import CombUnipotent.LeviExtension.PencilDoubleProjection
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # Exceptional descent separates the two position ranges -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}

/-- Exceptional descent separates the two position ranges. -/
theorem pencil_double_separation (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum) (he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = true) : orthogonal s.dual = true ∧ position (momentDescent xs n) (kappa s xs.sum n) = 0 := by
  have hpos :=
    top_position (h.descent hp).sorted (h.kappa_pos hp.sorted hn)
      (h.kappa_ge hp.sorted)
  by_cases hU : first (momentDescent xs n) ≤ kappa s xs.sum n
  · have horth : orthogonal s.dual = true := by
      unfold exceptional at he
      rw [if_pos hU] at he
      cases hh : orthogonal s.dual
      · simp [hh] at he
      · rfl
    refine ⟨horth, ?_⟩
    rw [hpos, if_pos hU]
  · have hlt : kappa s xs.sum n < first (momentDescent xs n) := by
      omega
    have horth : orthogonal s.dual = true :=
      (pencil_double_projection h hp hlt).1
    have hfalse : False := by
      simpa [exceptional, hU, horth] using he
    exact hfalse.elim

end BMSZ.Theory.LeviExtension.Effective
