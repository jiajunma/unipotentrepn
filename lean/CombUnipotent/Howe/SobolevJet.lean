import CombUnipotent.Howe.SobolevCommutation
import CombUnipotent.Howe.PolynomialBound

/-!
# A seminorm measuring the first derivatives

Keep this particular sum when improving the order of a smoothing
error. An arbitrary larger continuous seminorm would lose the
finite compact word estimate.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Scale Filter Topology

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} (D : Fin n → E →L[ℂ] E) (q : Controlled π)

def jet : Seminorm ℂ E := q.p + ∑ i, q.p.comp (D i).toLinearMap

theorem jet_apply (x : E) : jet D q x = q.p x + ∑ i, q.p (D i x) := by
  have h (s : Finset (Fin n)) :
      (∑ i ∈ s, q.p.comp (D i).toLinearMap) x = ∑ i ∈ s, q.p (D i x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      change q.p (D i x) + _ = _
      rw [ih]
  exact congrArg (q.p x + ·) (h _)

theorem jet_continuous : Continuous (jet D q) := by
  change Continuous (fun x ↦ jet D q x)
  simp only [jet_apply]
  exact q.cont.add (continuous_finsetSum _ fun i _ ↦ q.cont.comp (D i).continuous)

theorem jet_zero (x : E) : q.p x ≤ jet D q x := by
  rw [jet_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)

theorem jet_one (i : Fin n) (x : E) : q.p (D i x) ≤ jet D q x := by
  rw [jet_apply]
  exact (Finset.single_le_sum (f := fun k ↦ q.p (D k x))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (apply_nonneg _ _))

theorem sum_bound (v : Fin n → E) : q.p (∑ i, v i) ≤ ∑ i, q.p (v i) := by
  suffices h : ∀ s : Finset (Fin n), q.p (∑ i ∈ s, v i) ≤ ∑ i ∈ s, q.p (v i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)

theorem derived_jet [ContinuousSMul ℂ E] (v : Box n) (x : E) :
    q.p (Scale.derived D v x) ≤ (∑ i, ‖(v i : ℂ)‖) * jet D q x := by
  simp only [Scale.derived,sum_apply,Finset.sum_mul]
  refine (sum_bound q _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  change q.p ((v i : ℂ) • D i x) ≤ _
  rw [map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (jet_one _ _ i x) (norm_nonneg _)

end BMSZ.Howe.Sobolev
