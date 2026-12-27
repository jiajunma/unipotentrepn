import CombUnipotent.Analysis.OpenCellFrechetEstimate

/-!
# A factorized estimate for continuous bilinear pairings

Seminorms can have null spaces. Scaling by the seminorm plus a strictly
positive parameter avoids dividing by zero.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open Filter
open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

theorem pairing_of_unit {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (h : ∀ x y, p x < 1 → q y < 1 → ‖B x y‖ < 1) (x : E) (y : F) :
    ‖B x y‖ ≤ p x * q y := by
  have ht : Tendsto (fun ε : ℝ ↦ (p x + ε) * (q y + ε)) (𝓝[>] 0) (𝓝 (p x * q y)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun ε : ℝ ↦ (p x + ε) * (q y + ε)) by fun_prop).tendsto 0
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let a := p x + ε
  let b := q y + ε
  have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  have hb : 0 < b := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  have hx : p ((a : ℂ)⁻¹ • x) < 1 := by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,inv_mul_lt_one₀ ha]
    exact lt_add_of_pos_right _ hε
  have hy : q ((b : ℂ)⁻¹ • y) < 1 := by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le,inv_mul_lt_one₀ hb]
    exact lt_add_of_pos_right _ hε
  have hh := h _ _ hx hy
  rw [map_smul B,LinearMap.smul_apply,map_smul,norm_smul,norm_smul,norm_inv,norm_inv,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le,
    inv_mul_lt_one₀ ha,inv_mul_lt_iff₀' hb] at hh
  exact hh.le

theorem pairing_seminorms [TopologicalSpace E] [TopologicalSpace F]
    [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2)) :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F), Continuous p ∧ Continuous q ∧
      ∀ x y, ‖B x y‖ ≤ p x * q y := by
  have hh : {z : E × F | ‖B z.1 z.2‖ < 1} ∈ 𝓝 (0,0) :=
    (hB.norm.continuousAt (x := (0,0))).preimage_mem_nhds (gt_mem_nhds (show ‖B 0 0‖ < (1 : ℝ) by simp))
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hs⟩ := ((PolynormableSpace.hasBasis_zero_ball ℂ E).prod_nhds
    (PolynormableSpace.hasBasis_zero_ball ℂ F)).mem_iff.mp hh
  exact ⟨p,q,hp,hq,pairing_of_unit fun x y hx hy ↦
    hs (a := (x,y)) ⟨p.mem_ball_zero.mpr hx,q.mem_ball_zero.mpr hy⟩⟩

end BMSZ.Analysis.OpenCell.Frechet
