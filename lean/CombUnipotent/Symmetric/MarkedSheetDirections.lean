import CombUnipotent.Symmetric.MarkedCircleLift

/-! # Velocities of the compact line subgroups on the two unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature Cartan

variable {n : ℕ} {x : Marked n} {g : GroupLabel} {s : Signs}

theorem UnitaryFrame.plain_coordinates {B : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) B) (hg : g.1 = false) :
    CircleCoordinates (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (h.plainEquiv hg).toMonoidHom).map (Sheet.Lines B).subtype)
      B x true := by
  rw [Subgroup.map_map]
  exact ordinary_coordinates _ _ _ _ (continuous_subtypeVal.comp (h.plain_continuous hg))
    (h.plain_apply hg) (fun _ ↦ Sheet.scalar_plain hg _)

theorem UnitaryFrame.cover_coordinates {B : Basis (Fin n) ℂ (V (true, s))}
    (h : x.UnitaryFrame (signatureSpace (true, s)) B) :
    CircleCoordinates (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map h.coverEquiv.toMonoidHom).map (Sheet.Lines B).subtype) B x true where
  entries := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨Det.project x z, hz, h.cover_apply z⟩
  lift v hv := by
    refine ⟨fun t ↦ (h.coverEquiv (Det.up (t • v))).val,
      continuous_subtypeVal.comp (h.cover_continuous.comp (up_path v)), ?_,
      fun t ↦ ⟨_, ⟨Det.up (t • v), hv t, rfl⟩, rfl⟩, ?_, fun t ↦ h.cover_apply _⟩
    · dsimp only
      rw [zero_smul, Det.up_zero, map_one]
      rfl
    · simp_rw [h.cover_phase]
      exact (phase_path v 0).differentiableAt

end BMSZ.Counting.Symmetric.Marked
