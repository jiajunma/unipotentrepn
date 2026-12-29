import CombUnipotent.Howe.PowerApproximation

/-!
# Passing from a comparison on cones to estimates at dyadic scales

The tail estimate uses only a real function tending to zero at positive
scales. This avoids an infinite sum inside a Fréchet space.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology

theorem halve_tends : Tendsto (fun h : ℝ ↦ h/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (show Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).div_const 2
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact half_pos (show 0 < h from hh)

theorem dyadic_tail {u : ℝ → ℝ} {D b : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hs : ∀ t : ℝ, 0 < t → t < b → u t ≤ u (t/2) + t * D)
    (h : ℝ) (hh : 0 < h) (hb : h < b) : u h ≤ 2 * h * D := by
  let r (k : ℕ) := h * (1/2:ℝ)^k
  have hr (k : ℕ) : r (k+1) = r k / 2 := by unfold r; rw [pow_succ]; ring
  have hp (k : ℕ) : 0 < r k ∧ r k < b := by
    induction k with
    | zero => simpa only [r, pow_zero, mul_one] using And.intro hh hb
    | succ k ih =>
      rw [hr]
      exact ⟨half_pos ih.1, (half_lt_self ih.1).trans ih.2⟩
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul h
  have hv : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun k ↦ (hp k).1⟩
  have hc (k : ℕ) : u h ≤ u (r k) + 2 * (h-r k) * D := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      rw [hr]
      linarith only [ih, hs (r k) (hp k).1 (hp k).2]
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((hu.comp hv).add (((ht.const_sub h).const_mul 2).mul_const D)) hc

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {n : ℕ} {D : Fin n → E →L[ℂ] E} {B : Fin n → F →L[ℂ] F}

/-- A polynomial comparison on vectors with bounded relative first derivatives. -/
def PowerBound (T : E →L[ℂ] F) (p : Controlled σ) (q : Controlled π)
    (D : Fin n → E →L[ℂ] E) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v,
    (∀ j, q.p (D j v) ≤ R * q.p v) → q.p v ≤ C * R^N * p.p (T v)

/-- A convenient comparison with a freely chosen small positive scale. -/
def ScaleBound (T : E →L[ℂ] F) (p : Controlled σ) (q : Controlled π)
    (D : Fin n → E →L[ℂ] E) (m : ℕ) (C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ v,
    (∀ j, h^2 * q.p (D j v) ≤ q.p v) → h^m * q.p v ≤ C * p.p (T v)

variable {T : E →L[ℂ] F} {p : Controlled σ} {q : Controlled π} {m : ℕ} {C : ℝ}

theorem PowerBound.scale (a : PowerBound T p q D) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ScaleBound T p q D m C := by
  obtain ⟨N, C, hc, he⟩ := a
  refine ⟨2*N, C, hc, fun h hh hh' v hv ↦ ?_⟩
  have hp : 0 < h^2 := by positivity
  have hl := he (h^2)⁻¹ (one_le_inv₀ hp |>.mpr (pow_le_one₀ hh.le hh')) v
    (fun j ↦ (le_inv_mul_iff₀ hp).mpr (hv j))
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le N)).trans_eq
  rw [inv_pow]
  field_simp

theorem ScaleBound.compare (a : ScaleBound T p q D m C) (hc : 0 < C)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (v : E) {U V : ℝ}
    (hu : p.p (T v) ≤ h^m * U) (hv : ∀ j, h * q.p (D j v) ≤ V) (hV : 0 ≤ V) :
    q.p v ≤ C * U + h * V := by
  have hp : 0 < h^m := by positivity
  by_cases e : ∀ j, h^2 * q.p (D j v) ≤ q.p v
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hh.le hV)
    apply le_of_mul_le_mul_left _ hp
    exact (a h hh hh' v e).trans ((mul_le_mul_of_nonneg_left hu hc.le).trans_eq (by ring))
  push Not at e
  obtain ⟨j, hj⟩ := e
  have hz : 0 ≤ U := nonneg_of_mul_nonneg_right ((apply_nonneg _ _).trans hu) hp
  refine le_add_of_nonneg_of_le (mul_nonneg hc.le hz) (hj.le.trans ?_)
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv j) hh.le

end BMSZ.Howe.Scale
