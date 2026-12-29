import CombUnipotent.Analysis.NativeRallisReductiveAxis
import CombUnipotent.Analysis.NativeRallisReductiveAverage
import CombUnipotent.Analysis.NativeRallisSourceDiagonal

/-! # Local orbit estimates and the derivative of a diagonal coefficient -/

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

theorem ExactCost.controlled (h : ExactCost d π p) (hp : Continuous p) :
    ∃ q : BMSZ.Howe.Scale.Controlled π, q.p = p := by
  obtain ⟨m,hm⟩ := h
  exact ⟨⟨p,hp,fun g ↦ (d.radius.cost g)^m,fun g ↦ pow_pos (d.radius.pos g) _,
    d.radius.continuous_cost.pow m,hm⟩,rfl⟩

theorem local_bound (h : ExactCost d π p) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ x, p (π (M.chart.d i t) x) ≤ (1 + C * |t|) * p x := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨L,hl⟩ := d.speed i
  obtain ⟨C,hC,hb⟩ := d.radius.local_power hl m
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht x
  exact (hm _ _).trans (mul_le_mul_of_nonneg_right ht (apply_nonneg _ _))

theorem diagonal_bound (hd : ∀ i, Generates π (M.chart.d i) (D i)) {J : Form E}
    (hj : ∀ x, J x x = ↑((p x)^2)) (hc : Continuous p) (hg : ExactCost d π p) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |(J x (D i x)).re| ≤ C * (p x)^2 := by
  obtain ⟨C,hC,hb⟩ := local_bound hg i
  refine ⟨C,hC,fun x ↦ ?_⟩
  let L : E →L[ℂ] ℂ := ⟨J x,form_continuous hj hc x⟩
  apply derivative_estimate (test_zero hd i x L)
  filter_upwards [hb] with t ht
  change (J x (π (M.chart.d i t) x)).re ≤ (J x (π (M.chart.d i 0) x)).re + _
  have hz : M.chart.d i 0 = 1 := (M.chart.dir (axis i)).zero
  rw [hz,map_one,one_apply_eq_self,hj,Complex.ofReal_re]
  apply (Complex.re_le_norm _).trans
  apply (HasForm.bounded hj x _).trans
  apply (mul_le_mul_of_nonneg_left (ht x) (apply_nonneg _ _)).trans
  exact le_of_eq (by ring)

end BMSZ.Analysis.OpenCell.Reductive
