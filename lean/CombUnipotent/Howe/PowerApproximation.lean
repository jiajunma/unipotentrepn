import CombUnipotent.Howe.OrbitControl
import CombUnipotent.Analysis.OpenCellFrechetContinuous

/-!
# Arbitrary order cancellation by iterating the error of a smoothing

Each factor gains one power of the scale for a possibly larger
continuous seminorm. The complementary smoothing still requires only
one inverse power for any first derivative, independently of the order.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.OpenCell.Frechet Filter Topology

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)} {n : ℕ}
  {D : Fin n → E →L[ℂ] E} {B : Fin n → F →L[ℂ] F}

/-- Estimates for a family at small positive scales. -/
structure Smoothing (π : G →* (E →L[ℂ] E)) (D : Fin n → E →L[ℂ] E) where
  A : ℝ → E → E
  close : ∀ q : Controlled π, ∃ (p : Controlled π) (C : ℝ), 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, q.p (x - A h x) ≤ C * h * p.p x
  bounded : ∀ q : Controlled π, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, q.p (A h x) ≤ C * q.p x ∧
      ∀ j, h * q.p (D j (A h x)) ≤ C * q.p x

namespace Smoothing

variable (S : Smoothing π D)

def residual (S : Smoothing π D) (h : ℝ) : ℕ → E → E
  | 0, x => x
  | k+1, x => residual S h k (x - S.A h x)

def approx (k : ℕ) (h : ℝ) (x : E) : E := x - S.residual h k x

theorem approx_succ (k : ℕ) (h : ℝ) (x : E) :
    S.approx (k+1) h x = S.A h x + S.approx k h (x - S.A h x) := by
  simp only [approx, residual]
  abel

theorem intertwines (R : Smoothing σ B) (T : E →L[ℂ] F)
    (he : ∀ h x, T (S.A h x) = R.A h (T x)) (k : ℕ) (h : ℝ) (x : E) :
    T (S.approx k h x) = R.approx k h (T x) := by
  induction k generalizing x with
  | zero => simp [approx, residual]
  | succ k ih =>
    rw [approx_succ, approx_succ, map_add, ih, map_sub, he]

theorem power (q : Controlled π) (k : ℕ) :
    ∃ (p : Controlled π) (C : ℝ), 0 < C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, q.p (S.residual h k x) ≤ C * h^k * p.p x := by
  induction k with
  | zero => exact ⟨q, 1, one_pos, .of_forall fun h x ↦ by simp [residual]⟩
  | succ k ih =>
    obtain ⟨p, C, hc, hC⟩ := ih
    obtain ⟨b, F, hf, hF⟩ := S.close p
    refine ⟨b, C * F, mul_pos hc hf, ?_⟩
    filter_upwards [hC, hF, self_mem_nhdsWithin] with h h₁ h₂ hh x
    have hp : 0 < h := hh
    exact (h₁ (x - S.A h x)).trans ((mul_le_mul_of_nonneg_left (h₂ x)
      (by positivity : 0 ≤ C * h^k)).trans_eq (by ring))

theorem approx_bound (q : Controlled π) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
      q.p (S.approx k h x) ≤ C * q.p x ∧
      ∀ j, h * q.p (D j (S.approx k h x)) ≤ C * q.p x := by
  obtain ⟨C, hc, hC⟩ := S.bounded q
  induction k with
  | zero =>
    exact ⟨1, one_pos, .of_forall fun h x ↦ by simp [approx, residual, apply_nonneg]⟩
  | succ k ih =>
    obtain ⟨R, hr, hR⟩ := ih
    refine ⟨C + R * (1+C), by positivity, ?_⟩
    filter_upwards [hC, hR, self_mem_nhdsWithin] with h h₁ h₂ hh x
    have hp : 0 < h := hh
    have he : q.p (x - S.A h x) ≤ (1+C) * q.p x := by
      rw [add_mul, one_mul]
      exact (sub_le _ _ _).trans (add_le_add le_rfl (h₁ x).1)
    have hf := mul_le_mul_of_nonneg_left he hr.le
    rw [S.approx_succ, add_mul, mul_assoc R]
    refine ⟨(map_add_le_add _ _ _).trans
      (add_le_add (h₁ x).1 ((h₂ _).1.trans hf)), fun j ↦ ?_⟩
    rw [map_add]
    apply (mul_le_mul_of_nonneg_left (map_add_le_add q.p _ _) hp.le).trans
    rw [mul_add]
    exact add_le_add ((h₁ x).2 j) (((h₂ _).2 j).trans hf)

theorem tends (q : Controlled π) (x : E) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun h ↦ q.p (x - S.approx k h x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨p, C, _, hC⟩ := S.power q k
  have ht : Tendsto (fun h ↦ C * h^k * p.p x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [zero_pow hk.ne'] using
      (((show Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow k).const_mul C).mul_const (p.p x)
  refine squeeze_zero' (.of_forall fun h ↦ apply_nonneg _ _) ?_ ht
  filter_upwards [hC] with h hh
  simpa only [approx, sub_sub_cancel] using hh x

end Smoothing

theorem moment_estimate (S : Smoothing π D) (q : Controlled π) (k : ℕ) :
    ∃ (p : Controlled π) (C : ℝ), 0 < C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, q.p (x - S.approx k h x) ≤ C * h^k * p.p x := by
  simpa only [Smoothing.approx, sub_sub_cancel] using S.power q k

end BMSZ.Howe.Scale
