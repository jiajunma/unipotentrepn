import CombUnipotent.Analysis.NativeRallisSourcePolynomial

/-! # A finite list of powers makes the central operator bounded -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polynomial

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

theorem graph_norm (q : Seminorm ℂ E) (hq : Continuous q) (hf : HasForm q)
    {T : Module.End ℂ E} (hc : Continuous T)
    {P : ℂ[X]} (hm : P.Monic) (hn : 0 < P.natDegree) (ha : aeval T P = 0) :
    ∃ r : Seminorm ℂ E, Continuous r ∧ HasForm r ∧ q ≤ r ∧
      (∀ x, (r x)^2 = ∑ i : Fin P.natDegree, (q ((T^i.val) x))^2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, r (T x) ≤ C * r x := by
  let p (i : Fin P.natDegree) := q.comp (T^i.val)
  have hh (n : ℕ) : Continuous (T^n : Module.End ℂ E) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hc
  have hp (i) : HasForm (p i) := hf.comp _
  obtain ⟨r,hr,he⟩ := HasForm.sum hp
  have ht : Continuous r := sqrt_sum_continuous (p := p) (fun i ↦ hq.comp (hh _)) he
  have hle (x i) : q ((T^(i:Fin P.natDegree).val) x) ≤ r x :=
    sqrt_sum_le (p := p) he x i
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖
  have h₀ : 0 ≤ c := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  refine ⟨r,ht,hr,fun x ↦ ?_,he,∑ _ : Fin P.natDegree, c,Finset.sum_nonneg
    (fun _ _ ↦ h₀),fun x ↦ ?_⟩
  · simpa only [pow_zero,one_apply_eq_self] using hle x ⟨0,hn⟩
  rw [Finset.sum_mul]
  exact sqrt_sum_bound (p := p) he _ _ (next_power hm ha q x _ (apply_nonneg _ _)
    (fun i hi ↦ hle x ⟨i,hi⟩))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
