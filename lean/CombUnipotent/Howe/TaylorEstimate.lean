import CombUnipotent.Howe.TaylorAxis
import CombUnipotent.Howe.SmoothKernel

/-! # Combining seminorm errors of a given order in product coordinates -/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Finset
open scoped NNReal

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {n m : ℕ} {p : Seminorm ℂ E}

/-- A single continuous seminorm controls the remainder for all input
vectors and all coordinates in the closed unit ball. -/
def Error (p : Seminorm ℂ E) (m : ℕ) (R : (Fin n → ℝ) → E → E) : Prop :=
  ∃ b : Seminorm ℂ E, Continuous b ∧ ∀ t x, ‖t‖ ≤ 1 → p (R t x) ≤ b x * ‖t‖^m

theorem Error.add {R S : (Fin n → ℝ) → E → E} (h : Error p m R) (g : Error p m S) :
    Error p m (fun t x ↦ R t x + S t x) := by
  obtain ⟨a,ha,b⟩ := h
  obtain ⟨c,hc,d⟩ := g
  refine ⟨a+c,ha.add hc,fun t x ht ↦ ?_⟩
  exact (map_add_le_add p _ _).trans
    ((add_le_add (b t x ht) (d t x ht)).trans_eq (add_mul _ _ _).symm)

theorem Error.sum {ι : Type} (s : Finset ι) (R : ι → (Fin n → ℝ) → E → E)
    (h : ∀ i ∈ s, Error p m (R i)) :
    Error p m (fun t x ↦ ∑ i ∈ s, R i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,continuous_const,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Error.project {n k : ℕ} (hk : k ≤ m) {q : Seminorm ℂ E}
    {R : (Fin n → ℝ) → E → E} (h : Error q (m-k) R)
    (D : E →L[ℂ] E) (hd : ∀ x, p (D x) ≤ q x) :
    Error p m (fun t : Fin (n+1) → ℝ ↦ fun x ↦
      weight k (t 0) • D (R (fun j ↦ t j.succ) x)) := by
  obtain ⟨a,ha,b⟩ := h
  refine ⟨a,ha,fun t x ht ↦ ?_⟩
  let u (j : Fin n) := t j.succ
  have hu : ‖u‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j ↦ norm_le_pi_norm t j.succ)
  have hb := (hd (R u x)).trans ((b u x (hu.trans ht)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu (m-k)) (apply_nonneg _ _)))
  have hw := (weight_bound k (t 0)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm t 0) k)
  rw [map_smul_eq_mul]
  refine (mul_le_mul hw hb (apply_nonneg _ _) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hk]

end BMSZ.Howe.Scale.Taylor

namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact
open scoped NNReal

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] {π : G →* (E →L[ℂ] E)}
  {n : ℕ} (d : Fin (n+1) → ℝ → G) (D : Fin (n+1) → E →L[ℂ] E)

def suffix (t : Fin (n+1) → ℝ) :=
  MatrixBox.word (fun j : Fin n ↦ d j.succ) (fun j ↦ t j.succ)

omit [PolynormableSpace ℂ E] in
theorem suffix_cost (q : Controlled π) (hd : ∀ i, Direction (d i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖t‖ ≤ 1 → q.cost (suffix d t) ≤ C := by
  have ht : Continuous (suffix d) :=
    (MatrixBox.cont _ (fun i : Fin n ↦ hd i.succ)).comp
      (continuous_pi fun j ↦ continuous_apply j.succ)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Fin (n+1) → ℝ) 1).image
    (q.continuous.comp ht)).bddAbove
  have hb (t) (h : ‖t‖ ≤ 1) : q.cost (suffix d t) ≤ C := hC
    ⟨t, by simpa only [Metric.mem_closedBall,dist_zero_right] using h,rfl⟩
  exact ⟨C,(q.pos _).trans_le (hb 0 (by simp)),hb⟩

theorem first_axis (a : Cofinal π) (hd : ∀ i, Direction (d i))
    (h : Generates π (d 0) (D 0)) (q : Controlled π) (m : ℕ) :
    Error q.p m (fun t x ↦ π (MatrixBox.word d t) x -
      partialSum (D 0) m (t 0) (π (suffix d t) x)) := by
  obtain ⟨C,hC,b⟩ := axis_cost q (hd 0)
  obtain ⟨r,hr⟩ := a (q.p.comp ((D 0)^m).toLinearMap) (q.cont.comp ((D 0)^m).continuous)
  obtain ⟨B,hB,c⟩ := suffix_cost d r hd
  let u : ℝ≥0 := ⟨C*B,by positivity⟩
  refine ⟨u • r.p,continuous_const.mul r.cont,fun t x ht ↦ ?_⟩
  have hb := (hr (π (suffix d t) x)).trans ((r.bound _ _).trans
    (mul_le_mul_of_nonneg_right (c t ht) (apply_nonneg _ _)))
  have hy : q.p (((D 0)^m) (π (suffix d t) x)) ≤ B*r.p x := hb
  have hv := axis_remainder q (hd 0) h hC b m (π (suffix d t) x)
    ((norm_le_pi_norm t 0).trans ht)
  change q.p (π (d 0 (t 0) * suffix d t) x - partialSum (D 0) m (t 0) (π (suffix d t) x)) ≤ _
  rw [map_mul,mul_apply_eq_comp]
  apply hv.trans
  exact mul_le_mul ((mul_le_mul_of_nonneg_left hy hC.le).trans_eq (mul_assoc _ _ _).symm)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm t 0) m) (by positivity)
    (mul_nonneg (mul_nonneg hC.le hB.le) (apply_nonneg _ _))

end BMSZ.Howe.Scale.Taylor
