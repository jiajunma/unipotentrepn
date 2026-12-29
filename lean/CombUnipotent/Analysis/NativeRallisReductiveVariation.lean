import CombUnipotent.Analysis.NativeRallisReductiveTrace

/-! # Cyclicity in the infinitesimal conjugation formula -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem trace_variation (X Y H : Module.End ℂ V) :
    trace ℂ V (Y * (H * X - X * H)) = trace ℂ V (H * (X * Y - Y * X)) := by
  simp only [mul_sub, map_sub]
  rw [trace_mul_comm ℂ Y (H * X), mul_assoc H X Y]
  rw [← mul_assoc Y X H, trace_mul_comm ℂ (Y * X) H]

end BMSZ.Analysis.OpenCell.Reductive
