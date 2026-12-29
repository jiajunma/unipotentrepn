import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Tactic.Abel

/-! # Tests for the extension of the differential of the real homomorphism -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

theorem form_coordinates_add {A : SmoothGroup} {D : LieData} (j : LieData.RealMap A D)
    (X Y U V : A.lie) :
    (j.map X + Complex.I • j.map Y) + (j.map U + Complex.I • j.map V) = j.map (X + U) + Complex.I • j.map (Y + V) := by
  simp only [map_add, smul_add]
  abel

theorem setting_mixed_surjective {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) :
    Function.Surjective (fun p : A.lie × A.lie ↦ S.identify.map (S.ι.diff p.1) + Complex.I • S.identify.map (S.ι.diff p.2)) := by
  intro Z
  obtain ⟨p, hp⟩ := S.form.2 Z
  obtain ⟨X, hX⟩ := p.1.property
  obtain ⟨Y, hY⟩ := p.2.property
  change S.identify.map (S.ι.diff X) = p.1.val at hX
  change S.identify.map (S.ι.diff Y) = p.2.val at hY
  change p.1.val + Complex.I • p.2.val = Z at hp
  refine ⟨(X, Y), ?_⟩
  change S.identify.map (S.ι.diff X) + Complex.I • S.identify.map (S.ι.diff Y) = Z
  rw [hX, hY]
  exact hp

end BMSZ.Counting.Symmetric.Marked.Cartan
