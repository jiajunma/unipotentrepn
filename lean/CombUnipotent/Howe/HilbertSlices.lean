import CombUnipotent.Howe.HilbertLift
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Uniform lifting of finite sums against a polar

A bound on the contractions by the Hilbert dual ball first gives
a bound on the opposite contractions by the polar of a seminorm.
A common choice of lifts keeps this bound up to a prescribed error
simultaneously for the whole polar.
-/

noncomputable section
namespace BMSZ.Howe
open Topology

variable {X E Y H : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {n : ℕ} (x : Fin n → X) (y : Fin n → Y) (p : Seminorm ℂ X)
  (Q : Y →L[ℂ] H) {r : ℝ}
  (h : ∀ L : H →L[ℂ] ℂ, ‖L‖ ≤ 1 → p (∑ i, L (Q (y i)) • x i) ≤ r)

include h in
theorem opposite_contraction (D : X →L[ℂ] ℂ) (hd : ∀ z, ‖D z‖ ≤ p z) :
    ‖∑ i, D (x i) • Q (y i)‖ ≤ r := by
  let v := ∑ i, D (x i) • Q (y i)
  obtain ⟨L,hL,hv⟩ := exists_dual_vector'' ℂ v
  have he : D (∑ i, L (Q (y i)) • x i) = L v := by
    simp only [v,map_sum,map_smul,smul_eq_mul,mul_comm]
  have ht := (hd _).trans (h L hL)
  rw [he,hv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at ht
  exact ht

include h in
theorem lifted_contraction (q : E →L[ℂ] Y) (T : E →L[ℂ] H)
    (ha : ∀ v (ε : ℝ), 0 < ε → ∃ z, q z = v ∧ ‖T z - Q v‖ ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Fin n → E, (∀ i, q (f i) = y i) ∧
      ∀ D : X →L[ℂ] ℂ, (∀ z, ‖D z‖ ≤ p z) → ‖∑ i, D (x i) • T (f i)‖ ≤ r + ε := by
  let c := ∑ i, p (x i)
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  let δ := ε / (c+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose f hf hu using fun i ↦ ha (y i) δ hδ
  refine ⟨f,hf,fun D hd ↦ ?_⟩
  have he : ‖(∑ i, D (x i) • T (f i)) - ∑ i, D (x i) • Q (y i)‖ ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, p (x i) * δ := Finset.sum_le_sum fun i _ ↦ by
        rw [← smul_sub,norm_smul]
        exact mul_le_mul (hd _) (hu i) (norm_nonneg _) (apply_nonneg _ _)
      _ = c * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (c+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ _ (by positivity : c+1 ≠ 0)
  have hh := norm_sub_norm_le (∑ i, D (x i) • T (f i)) (∑ i, D (x i) • Q (y i))
  have hh' := opposite_contraction x y p Q h D hd
  linarith

end BMSZ.Howe
