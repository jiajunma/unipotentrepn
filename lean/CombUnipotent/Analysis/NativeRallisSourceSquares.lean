import CombUnipotent.Analysis.NativeRallisSourceSquare

/-! # Sums of squares of finitely many continuous seminorms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]

variable {I : Type} [Fintype I] {p : I → Seminorm ℂ E}

theorem HasForm.sum (h : ∀ i, HasForm (p i)) :
    ∃ q : Seminorm ℂ E, HasForm q ∧ ∀ x, (q x)^2 = ∑ i, (p i x)^2 := by
  choose J hJ using h
  let A := ∑ i, J i
  have he (x : E) : A x x = ↑(∑ i, (p i x)^2) := by
    simp only [A,LinearMap.sum_apply,hJ,Complex.ofReal_sum]
  have hn (x : E) : Nonnegative (A x x) := by
    rw [he]
    exact ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg _,rfl⟩
  exact ⟨gauge hn, ⟨A,gauge_square hn⟩, fun x ↦
    Complex.ofReal_injective ((gauge_square hn x).symm.trans (he x))⟩

theorem HasForm.comp {F : Type} [AddCommGroup F] [Module ℂ F] {q : Seminorm ℂ F}
    (h : HasForm q) (T : E →ₗ[ℂ] F) : HasForm (q.comp T) := by
  obtain ⟨J,hJ⟩ := h
  exact ⟨pull J T,fun x ↦ hJ (T x)⟩

theorem sqrt_sum_continuous [TopologicalSpace E] (hp : ∀ i, Continuous (p i))
    {q : Seminorm ℂ E} (h : ∀ x, (q x)^2 = ∑ i, (p i x)^2) : Continuous q := by
  have he : ⇑q = fun x ↦ Real.sqrt (∑ i, (p i x)^2) := by
    funext x
    rw [← h,Real.sqrt_sq (apply_nonneg _ _)]
  rw [he]
  exact (continuous_finsetSum _ fun i _ ↦ (hp i).pow 2).sqrt

theorem sqrt_sum_le {q : Seminorm ℂ E} (h : ∀ x, (q x)^2 = ∑ i, (p i x)^2)
    (x : E) (i : I) : p i x ≤ q x := by
  apply le_of_sq_le_sq _ (apply_nonneg _ _)
  rw [h]
  exact Finset.single_le_sum (f := fun j ↦ (p j x)^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem sqrt_sum_bound {q : Seminorm ℂ E} (h : ∀ x, (q x)^2 = ∑ i, (p i x)^2)
    (x : E) (r : I → ℝ) (hr : ∀ i, p i x ≤ r i) :
    q x ≤ ∑ i, r i := by
  have hn (i) : 0 ≤ r i := (apply_nonneg _ _).trans (hr i)
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ ↦ hn i)
  rw [h, sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [sq]
    exact mul_le_mul (hr i)
      ((hr i).trans (Finset.single_le_sum (fun i _ ↦ hn i) hi)) (apply_nonneg _ _) (hn i)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
