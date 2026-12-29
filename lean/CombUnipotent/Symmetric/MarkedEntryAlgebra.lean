import CombUnipotent.Symmetric.MarkedWordRegular
import CombUnipotent.Symmetric.MarkedFieldCoefficient

/-! # Linear forms and induction for matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open BMSZ.Counting.Symmetric.Marked.Cartan

theorem entry_on_end {V : Type} [AddCommGroup V] [Module ℂ V] (v : V) (L : Dual ℂ V) :
    ∃ P : Dual ℂ (End ℂ V), ∀ T, P T = L (T v) := by exact ⟨{ toFun := fun T : End ℂ V ↦ L (T v), map_add' := by intros; simp, map_smul' := by intros; simp }, fun T ↦ rfl⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
