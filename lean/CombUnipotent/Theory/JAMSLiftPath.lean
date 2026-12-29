import CombUnipotent.Theory.JAMSGramPath
import CombUnipotent.Theory.JAMSCompactPart
import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # Lifting the normalizing path with constant phase -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath

open Matrix Analysis UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature

variable {g : GroupLabel}

/-- A determinant-one path has a lift of phase one on either sheet.
The inverse matrix is obtained by evaluating at the opposite time. -/
theorem lift_path (p : ℝ → Sq g) (hc : Continuous p) (hz : p 0 = 1)
    (ha : ∀ s t, p (s + t) = p s * p t)
    (hu : ∀ t, Signature.Unitary g (p t)) (hd : ∀ t, (p t).det = 1) :
    ∃ c : ℝ → group g, OpenCell.Compact.Direction c ∧
      (∀ t, projection g (c t) = p t) ∧ ∀ t, scalar g (c t) = 1 := by
  let a : ℝ → (Sq g)ˣ := fun t ↦
    ⟨p t, p (-t), by rw [← ha, add_neg_cancel, hz], by rw [← ha, neg_add_cancel, hz]⟩
  have hphase (t : ℝ) : Phase g (p t) 1 := by simp [Phase, hd]
  let c : ℝ → group g := fun t ↦ ⟨(a t, 1), hu t, hphase t⟩
  have hp : ∀ t, projection g (c t) = p t := fun _ ↦ rfl
  have hs : ∀ t, scalar g (c t) = 1 := fun _ ↦ rfl
  refine ⟨c, ?_, hp, hs⟩
  constructor
  · have hca : Continuous a := Units.continuous_iff.mpr ⟨hc, hc.comp continuous_neg⟩
    exact (hca.prodMk (continuous_const (y := (1 : ℂˣ)))).subtype_mk _
  · apply group_ext
    · rw [hp, hz, map_one]
    · rw [hs, map_one]
  · intro s t
    apply group_ext
    · rw [hp, ha, map_mul, hp, hp]
    · rw [hs, map_mul, hs, hs, one_mul]

/-- Normalize in the actual covering group. The phase at the compact
representative is exactly that of the original element. -/
theorem compact_representative (J : Sq g) (hj : J * J = 1)
    (hm : ∀ A : Sq g, Signature.Unitary g A ↔ Aᴴ * J * A = J) (x : group g) :
    ∃ (c : ℝ → group g) (k : compactPart g), OpenCell.Compact.Direction c ∧
      x * c (-1 / 2) = includeCompact g k ∧ scalar g (includeCompact g k) = scalar g x := by
  obtain ⟨p, hc, hz, ha, hu, hd, he⟩ :=
    gram_path J (projection g x) x.val.1.inv hj x.val.1.val_inv x.val.1.inv_val
      ((hm _).mp (form_preserved x))
  obtain ⟨c, hc', hp, hs⟩ := lift_path p hc hz ha (fun t ↦ (hm _).mpr (hu t)) hd
  obtain ⟨k, hk⟩ := in_compact_part (x * c (-1 / 2)) (by rw [map_mul, hp]; exact he)
  exact ⟨c, k, hc', hk, by rw [← hk, map_mul, hs, mul_one]⟩

end BMSZ.Theory.Paper.JAMS.PolarPath
