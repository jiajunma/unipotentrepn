import CombUnipotent.Analysis.NativeRallisReductiveDerived

/-! # The signed difference of compact and noncompact squares -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} {c : Frame V n}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {D : Fin n → E →L[ℂ] E}

abbrev Frame.KAxis (c : Frame V n) := {i : Fin n // c.compact i = true}
abbrev Frame.PAxis (c : Frame V n) := {i : Fin n // ¬ c.compact i = true}

def axes (c : Frame V n) (D : Fin n → E →L[ℂ] E) (i : c.KAxis) := D i.val

def compactSquare (c : Frame V n) (D : Fin n → E →L[ℂ] E) (x : E) :=
  ∑ i : c.KAxis, D i.val (D i.val x)

def casimir (c : Frame V n) (D : Fin n → E →L[ℂ] E) : Module.End ℂ E :=
  (∑ i : c.KAxis, (D i.val).toLinearMap * (D i.val).toLinearMap) -
    (∑ i : c.PAxis, (D i.val).toLinearMap * (D i.val).toLinearMap)

omit [IsTopologicalAddGroup E] in
theorem casimir_apply (x : E) :
    casimir c D x = compactSquare c D x - ∑ i : c.PAxis, D i.val (D i.val x) := by
  simp only [casimir,LinearMap.sub_apply,LinearMap.sum_apply]
  rfl

theorem casimir_continuous : Continuous (casimir c D) := by
  change Continuous fun x ↦ casimir c D x
  simp_rw [casimir_apply,compactSquare]
  exact (continuous_finsetSum _ fun i _ ↦ (D i.val).continuous.comp (D i.val).continuous).sub
    (continuous_finsetSum _ fun i _ ↦ (D i.val).continuous.comp (D i.val).continuous)

end BMSZ.Analysis.OpenCell.Reductive
