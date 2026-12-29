import CombUnipotent.Howe.SobolevControl

/-!
# Retaining the derivative seminorm in the smoothing error

Cancellation to order k costs only k iterations of the first jet.
In particular every family of seminorm estimates closed under
these jets can be used as the comparison family.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Scale Filter Topology
open Analysis.OpenCell.Frechet

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} (c : Scale.Coordinates G B n)
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ i, Generates π (c.d i) (D i))
  (hc : Cofinal π)

theorem jet_error (q : Controlled π) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
      q.p (x - (smoothing c hs hd hc).A h x) ≤ C * h * jet D q x := by
  obtain ⟨C,hC,e⟩ := first_error c hs hd q
  refine ⟨C,hC,?_⟩
  filter_upwards [e 1 one_pos] with h hh x
  simpa only [mul_one] using! hh (profile n 1 one_pos) x (jet D q x)
    (apply_nonneg _ _) (fun i ↦ jet_one D q i x)

variable [SeparatingDual ℂ E] {W : (E → ℝ) → Prop}
  (hw : ∀ q : Controlled π, W q.p → W (jet D q))
include hw

theorem jet_residual (q : Controlled π) (hq : W q.p) (k : ℕ) :
    ∃ (r : Controlled π) (C : ℝ), W r.p ∧ 0 < C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
        q.p ((smoothing c hs hd hc).residual h k x) ≤ C * h^k * r.p x := by
  induction k with
  | zero => exact ⟨q,1,hq,one_pos,.of_forall fun t x ↦ by simp [Smoothing.residual]⟩
  | succ k ih =>
    obtain ⟨r,C,hr,hC,he⟩ := ih
    obtain ⟨B,hB,e⟩ := jet_error c hs hd hc r
    refine ⟨jetControl D r c hs hd,C*B,hw r hr,mul_pos hC hB,?_⟩
    filter_upwards [he,e,self_mem_nhdsWithin] with t hu hv ht x
    have ht' : 0 < t := ht
    let y := x - (smoothing c hs hd hc).A t x
    change q.p ((smoothing c hs hd hc).residual t k y) ≤ C * B * t^(k+1) * jet D r x
    exact (hu y).trans ((mul_le_mul_of_nonneg_left (hv x) (by positivity :
      0 ≤ C * t^k)).trans_eq (by ring))

theorem jet_moment (q : Controlled π) (hq : W q.p) (k : ℕ) :
    ∃ (r : Controlled π) (C : ℝ), W r.p ∧ 0 < C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
        q.p (x - (smoothing c hs hd hc).approx k h x) ≤ C * h^k * r.p x := by
  simpa only [Smoothing.approx,sub_sub_cancel] using jet_residual c hs hd hc hw q hq k

end BMSZ.Howe.Sobolev
