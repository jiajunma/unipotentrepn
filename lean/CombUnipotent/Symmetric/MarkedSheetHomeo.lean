import CombUnipotent.Symmetric.MarkedSheetTopology
import CombUnipotent.Symmetric.MarkedMatrixCompact
import CombUnipotent.Symmetric.MarkedCircleCover

/-! # Topological identifications of the two unitary line subgroups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.UnitaryFrame
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {g : GroupLabel} {s : Signs} {x : Marked n}

section Plain
variable {B : Basis (Fin n) ℂ (V g)} (h : x.UnitaryFrame (signatureSpace g) B)
  (hg : g.1 = false)

theorem plain_continuous : Continuous (h.plainEquiv hg) := by
  apply Sheet.into_lines_of_base B (h.plainEquiv hg).toMonoidHom
  · let := matrixTopology B
    change Continuous fun z ↦ Sheet.forget B (h.plainEquiv hg z)
    simp_rw [h.plain_action]
    exact h.unitary_homeomorph.continuous
  · have hs (k : group g) : scalar g k = 1 := by
      simpa only [Phase, hg, Bool.false_eq_true, if_false] using phase_eq k
    simp_rw [hs]
    exact continuous_const

theorem plain_symm_continuous : Continuous (h.plainEquiv hg).symm := by
  let := matrixTopology B
  exact h.unitary_homeomorph.symm.continuous.comp (Sheet.forget_continuous B)

def plain_homeomorph : x.torus true ≃ₜ Sheet.Lines B :=
  { (h.plainEquiv hg).toEquiv with
    continuous_toFun := h.plain_continuous hg
    continuous_invFun := h.plain_symm_continuous hg }

theorem plain_maximal_compact :
    IsGreatest {H : Subgroup (Sheet.Lines B) | IsCompact (H : Set (Sheet.Lines B))}
      ((x.circleGroup true).map (h.plainEquiv hg).toMonoidHom) :=
  greatest_compact_map _ (h.plain_continuous hg) (h.plain_symm_continuous hg)
    (x.maximal_compact true)

end Plain

variable {B : Basis (Fin n) ℂ (V (true, s))} (h : x.UnitaryFrame (signatureSpace (true, s)) B)

theorem cover_continuous : Continuous h.coverEquiv := by
  apply Sheet.into_lines_of_base B h.coverEquiv.toMonoidHom
  · let := matrixTopology B
    change Continuous fun z ↦ Sheet.forget B (h.coverEquiv z)
    simp_rw [h.cover_action]
    exact h.unitary_homeomorph.continuous.comp x.project_continuous
  · change Continuous fun z ↦ scalar (true, s) (h.coverEquiv z).val
    simp_rw [h.cover_phase]
    exact Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)

theorem read_continuous : Continuous h.readCover := by
  let := matrixTopology B
  have hb : Continuous h.base :=
    h.unitary_homeomorph.symm.continuous.comp (Sheet.forget_continuous B)
  have hs : Continuous fun k : Sheet.Lines B ↦ k.val.val.2 :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  exact (hb.prodMk hs).subtype_mk fun k ↦ (h.readCover k).property

def cover_homeomorph : x.detCover ≃ₜ Sheet.Lines B :=
  { h.coverEquiv.toEquiv with
    continuous_toFun := h.cover_continuous
    continuous_invFun := h.read_continuous }

theorem cover_maximal_compact :
    IsGreatest {H : Subgroup (Sheet.Lines B) | IsCompact (H : Set (Sheet.Lines B))}
      (x.circleCover.map h.coverEquiv.toMonoidHom) :=
  greatest_compact_map _ h.cover_continuous h.read_continuous x.maximal_compact_cover

theorem flip_mem_compact : Sheet.flip B ∈ x.circleCover.map h.coverEquiv.toMonoidHom :=
  ⟨Det.deck x, x.deck_mem_circleCover, Subtype.ext h.cover_deck⟩

end BMSZ.Counting.Symmetric.Marked.UnitaryFrame
