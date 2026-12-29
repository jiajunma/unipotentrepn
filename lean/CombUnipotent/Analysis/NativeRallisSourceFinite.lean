import CombUnipotent.Analysis.NativeRallisSourceTest

/-! # Finite sums and changes of compact differential tests -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {E I : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable {p : Seminorm ℂ E} {D : I → E →L[ℂ] E} {f g : E → ℝ}

theorem Tested.zero (p : Seminorm ℂ E) (D : I → E →L[ℂ] E) :
    Tested p D (fun _ ↦ 0) :=
  (Tested.base p D).mono fun _ ↦ apply_nonneg _ _

theorem Tested.sum {ι : Type} {v : ι → E → ℝ} (s : Finset ι) (h : ∀ i, Tested p D (v i)) :
    Tested p D (fun x ↦ ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Tested.zero p D
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Tested.sum_apply {ι : Type} [Fintype ι] {V : ι → E → E}
    (h : ∀ i, Tested p D (fun x ↦ p (V i x))) :
    Tested p D (fun x ↦ p (∑ i, V i x)) :=
  (Tested.sum Finset.univ (v := fun i x ↦ p (V i x)) h).mono fun x ↦
    by grw [Finset.map_sum_le_sum]

theorem Tested.dominates {q : Seminorm ℂ E} (h : Tested p D q) {Y : E → E}
    (hh : ∀ T, CompactProduct D T → Tested p D (fun x ↦ p (T (Y x)))) :
    Tested p D (fun x ↦ q (Y x)) := by
  obtain ⟨s,c,hc,hs,hq⟩ := h
  let v (i : s) (x : E) := p (i.val (Y x))
  have hv (i : s) : Tested p D (v i) := hh i.val (hs i.val i.prop)
  apply ((Tested.sum Finset.univ hv).mul hc).mono
  intro x
  apply hq (Y x) _ (Finset.sum_nonneg (fun i _ ↦ apply_nonneg _ _))
  intro T hT
  exact Finset.single_le_sum (f := fun i ↦ v i x) (fun i _ ↦ apply_nonneg _ _)
    (Finset.mem_univ (⟨T,hT⟩ : s))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
