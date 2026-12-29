import CombUnipotent.Theory.JAMSCompactSignature
import CombUnipotent.Theory.JAMSCompactSignatureProofs

/-! # Compactness of the definite unitary group and its determinant cover -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow

open UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature Matrix

variable {g : GroupLabel}

theorem definite_matrix (h : g.2.1 = 0 ∨ g.2.2 = 0) {A : Sq g}
    (ha : Signature.Unitary g A) : A ∈ Matrix.unitaryGroup (Axis g) ℂ := by
  obtain ⟨c, hc, hs⟩ := definite_sign h
  apply positive_columns
  intro v w
  apply mul_left_cancel₀ hc
  rw [← definite_gram hs, ← definite_gram hs]
  exact ha v w

theorem signature_group_closed (g : GroupLabel) :
    IsClosed (group g : Set ((Sq g)ˣ × ℂˣ)) := by
  have hc : Continuous (fun p : (Sq g)ˣ × ℂˣ ↦ p.1.val) :=
    Units.continuous_val.comp continuous_fst
  exact ((isometry_closed (g := g) form_continuous).preimage hc).inter (phase_closed g)

/-- Both phases lie in the circle. This also treats the two points of the
determinant cover above the zero-dimensional group. -/
theorem signature_group_compact (h : g.2.1 = 0 ∨ g.2.2 = 0) :
    CompactSpace ↥(group g) := by
  apply isCompact_iff_compactSpace.mp
  apply ((ambient_compact (R := Sq g)).prod (ambient_compact (R := ℂ))).of_isClosed_subset
    (signature_group_closed g)
  intro x hx
  have hm : x.1.val ∈ Matrix.unitaryGroup (Axis g) ℂ :=
    definite_matrix (g := g) h hx.1
  exact ⟨in_unitary_range _ hm, in_unitary_range _ (phase_unitary (g := g) hm hx.2)⟩

end BMSZ.Theory.Paper.JAMS.CompactRow
