import CombUnipotent.LeviExtension.PencilDoubleSeparation
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The exceptional gap occurs at position zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : Module.End ℂ V}

/-- The exceptional gap occurs at position zero. -/
theorem pencil_double_dimension (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum) (hc : HasColumns T (doubledOrbit s xs n)) (he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = true) : column T 0 = kappa s xs.sum n + 1 ∧ column T 1 + 1 = kappa s xs.sum n := by
  have hUeq : first (momentDescent xs n) = second xs + (n - xs.tail.sum) := by
    simp only [momentDescent, first_addFirst, first_tail]
  have hU : first (momentDescent xs n) ≤ kappa s xs.sum n := by
    cases ho : orthogonal s with
    | false =>
        have od : orthogonal s.dual = true := by
          simp [orthogonal_dual, ho]
        by_contra hnot
        simp [exceptional, od, hnot] at he
    | true =>
        have hn' : n = xs.tail.sum := h.naive (by simp [ho])
        have hd : n - xs.tail.sum = 0 := by
          simp [hn']
        rw [hUeq, hd, Nat.add_zero]
        cases hq : quaternionic s with
        | false =>
            have hlt : second xs < first xs :=
              h.ortho (by simp [hq]) (by simp [ho])
            have hle : second xs ≤ first xs - 1 := by
              omega
            simpa [h.kappa_eq, hq, ho] using hle
        | true =>
            simpa [h.kappa_eq, hq] using second_le_first hp.sorted
  have hpos : position (momentDescent xs n) (kappa s xs.sum n) = 0 := by
    have ht := top_position (h.descent hp).sorted
      (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted)
    simpa [hU] using ht
  have hgap := gap_pattern (T := T) (o := orthogonal s.dual)
    (xs := momentDescent xs n) (k := kappa s xs.sum n)
    (h.descent hp) (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted) hc
  dsimp only at hgap
  rw [if_pos he, hpos] at hgap
  exact hgap

end BMSZ.Theory.LeviExtension.Effective
