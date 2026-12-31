import CombUnipotent.LeviExtension.PencilDoubleEntry
import CombUnipotent.LeviExtension.PencilDoubleRange
import CombUnipotent.Orbit.Doubling
import CombUnipotent.Orbit.Eigenflag.Gap

/-! # The strict inequality forces the dual orthogonality and the top-first shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open DualPart (momentDescent)
open scoped Classical

variable {s : Kind} {xs : DualPart} {n : ℕ}

/-- The strict inequality forces the dual orthogonality and the top-first shift. -/
theorem pencil_double_projection (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hlt : kappa s xs.sum n < first (momentDescent xs n)) : orthogonal s.dual = true ∧ first (momentDescent xs n) = kappa s xs.sum n + 1 := by
  have hU : first (momentDescent xs n) = second xs + (n - xs.tail.sum) :=
    pencil_double_entry
  have hq : quaternionic s = false := by
    cases hqs : quaternionic s with
    | false => rfl
    | true =>
      have hnt : n = xs.tail.sum :=
        h.naive (Or.inr (by simp [hqs]))
      have hd : n - xs.tail.sum = 0 := by
        omega
      have hkin : kappa s xs.sum n = first xs := by
        rw [h.kappa_eq]
        simp [hqs]
      have hU' : first (momentDescent xs n) = second xs := by
        rw [hU, hd]
        simp
      have hlt' := hlt
      rw [hkin, hU'] at hlt'
      have hba : second xs ≤ first xs := second_le_first hp.sorted
      omega
  have ho : orthogonal s = false := by
    cases hos : orthogonal s with
    | false => rfl
    | true =>
      have hnt : n = xs.tail.sum :=
        h.naive (Or.inl (by simp [hos]))
      have hd : n - xs.tail.sum = 0 := by
        omega
      have hkin : kappa s xs.sum n = first xs - 1 := by
        rw [h.kappa_eq]
        simp [hq, hos]
      have hU' : first (momentDescent xs n) = second xs := by
        rw [hU, hd]
        simp
      have hlt' := hlt
      rw [hkin, hU'] at hlt'
      have horth : second xs < first xs :=
        h.ortho (by simp [hq]) (by simp [hos])
      omega
  have hdual : orthogonal s.dual = true := by
    simp [orthogonal_dual, ho]
  refine ⟨hdual, ?_⟩
  have hkin : kappa s xs.sum n =
      first xs + 1 - (n - xs.tail.sum) := by
    rw [h.kappa_eq]
    simp [hq, ho]
  by_cases hnt : n = xs.tail.sum
  · have hkin' : kappa s xs.sum n = first xs + 1 := by
      rw [hkin, hnt]
      simp
    have hU' : first (momentDescent xs n) = second xs := by
      rw [hU, hnt]
      simp
    rw [hkin', hU'] at hlt
    have hba : second xs ≤ first xs := second_le_first hp.sorted
    omega
  · have hd : n - xs.tail.sum = 1 := by
      have hle := h.le
      have hextra := h.extra
      omega
    have hab : first xs = second xs := h.balanced hnt
    have hkin' : kappa s xs.sum n = first xs := by
      rw [hkin, hd]
      simp
    have hU' : first (momentDescent xs n) = second xs + 1 := by
      rw [hU, hd]
    rw [hU', hkin']
    omega

end BMSZ.Theory.LeviExtension.Effective
