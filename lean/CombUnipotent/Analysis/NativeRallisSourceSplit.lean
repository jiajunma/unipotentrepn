import CombUnipotent.Analysis.NativeRallisSourceEnergy

/-! # Summing the derivative inequalities in the noncompact directions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {p : Seminorm ℂ E} {J : Form E}

theorem split_sum {ι : Type} [Fintype ι] (D : ι → E →ₗ[ℂ] E)
    (hj : ∀ x, J x x = ↑((p x)^2))
    (hd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |(J x (D i x)).re| ≤ C * (p x)^2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ∑ i, (p (D i x))^2 ≤
      K * (p x)^2 - 2 * (J x (∑ i, D i (D i x))).re := by
  choose C hC hc using hd
  let k (i : ι) := 2 * C i * (2 * (1+C i))
  have hk (i) : 0 ≤ k i := by
    unfold k
    have := hC i
    positivity
  refine ⟨∑ i, k i,Finset.sum_nonneg fun i _ ↦ hk i,fun x ↦ ?_⟩
  rw [map_sum,Complex.re_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ energy (hC i) (D i) hj (hc i) x

theorem sum_control {x y z : E} {r k K u : ℝ}
    (hj : ∀ x, J x x = ↑((p x)^2)) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hx : p x ≤ r) (hy : p y ≤ r) (hz : p z ≤ K * p x)
    (hu : u ≤ k * (p x)^2 - 2 * (J x (y - z)).re) :
    u ≤ (k + 2 + 2*K) * r^2 := by
  have hr : 0 ≤ r := (apply_nonneg _ _).trans hx
  have hf : (p x)^2 ≤ r^2 := pow_le_pow_left₀ (apply_nonneg _ _) hx _
  have hb : -(J x y).re ≤ r * r :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      ((HasForm.bounded hj x y).trans (mul_le_mul hx hy (apply_nonneg _ _) hr)))
  have hc : (J x z).re ≤ r * (K * r) :=
    (Complex.re_le_norm _).trans ((HasForm.bounded hj x z).trans
      (mul_le_mul hx (hz.trans (mul_le_mul_of_nonneg_left hx hK))
        (apply_nonneg _ _) hr))
  rw [map_sub,Complex.sub_re] at hu
  linarith only [hu,hb,hc,mul_le_mul_of_nonneg_left hf hk]

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
