import CombUnipotent.Analysis.NativeRallisReductiveEnergy
import CombUnipotent.Analysis.NativeRallisReductiveBracket
import CombUnipotent.Analysis.NativeRallisSourceFinite

/-! # Control of each direction in terms of compact words -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E} {p : Seminorm ℂ E}

omit [IsUniformAddGroup E] in
theorem compact_test (c : Frame V n) (D : Fin n → E →L[ℂ] E) (p : Seminorm ℂ E) (i : c.KAxis) :
    Tested p (axes c D) (fun x ↦ p (D i.val x)) :=
  (Tested.base p (axes c D)).pre i

omit [IsUniformAddGroup E] in
theorem laplace_test (c : Frame V n) (D : Fin n → E →L[ℂ] E) (p : Seminorm ℂ E) :
    Tested p (axes c D) (fun x ↦ p (compactSquare c D x)) :=
  Tested.sum_apply (V := fun i x ↦ axes c D i (axes c D i x))
    fun i ↦ (compact_test c D p i).pre i

theorem split_test (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (hf : HasForm p) (hc : Continuous p) (hg : ExactCost d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir c D x) ≤ K * p x)
    (i : c.PAxis) :
    Tested p (axes c D) (fun x ↦ p (D i.val x)) := by
  obtain ⟨C,hC,hb⟩ := split_bound hd hf hc hg hT
  refine (((Tested.base p (axes c D)).add (laplace_test c D p)).mul hC).mono
    fun x ↦ hb x _ ?_ ?_ i
  · exact le_add_of_nonneg_right (apply_nonneg _ _)
  exact le_add_of_nonneg_left (apply_nonneg _ _)

theorem first_test [ContinuousSMul ℂ E] (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (hf : HasForm p) (hc : Continuous p) (hg : ExactCost d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir c D x) ≤ K * p x)
    (X : c.lie) :
    Tested p (axes c D) (fun x ↦ p (infinitesimal c D X x)) := by
  have ha (i) : Tested p (axes c D) (fun x ↦ p (D i x)) := by
    by_cases hi : c.compact i = true
    · exact compact_test c D p ⟨i,hi⟩
    exact split_test hd hf hc hg hT ⟨i,hi⟩
  simp_rw [infinitesimal_expand]
  apply Tested.sum_apply (V := fun j x ↦ ((c.a.equivFun X j) : ℂ) • D j x)
  intro j
  simp_rw [map_smul_eq_mul]
  exact (ha j).mul (norm_nonneg _)

end BMSZ.Analysis.OpenCell.Reductive
