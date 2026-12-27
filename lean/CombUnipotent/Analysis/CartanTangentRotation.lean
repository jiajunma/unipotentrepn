import CombUnipotent.Analysis.CartanPatchHaar

/-! # Conjugation by a compact subgroup preserves the determinant density -/

noncomputable section
namespace BMSZ.Analysis.Polar

open Set Matrix

variable {ι G B : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedRing B] [NormedAlgebra ℝ B]
  (ρ : G →* B) (Φ : (ι → ℝ) →ₗ[ℝ] B) (p : B →L[ℝ] (ι → ℝ))
  (hp : ∀ w, p (Φ w) = w) {K : Subgroup G}
  (hr : ∀ (k : K) w, ∃ u, Φ u = ρ (k:G)⁻¹ * Φ w * ρ k)

def rotation (g : G) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' {
    toFun := fun w ↦ p (ρ g⁻¹ * Φ w * ρ g)
    map_add' := by simp [mul_add,add_mul]
    map_smul' := by simp }

theorem rotation_apply (g : G) (w : ι → ℝ) : rotation ρ Φ p g *ᵥ w = p (ρ g⁻¹ * Φ w * ρ g) :=
  LinearMap.toMatrix'_mulVec _ _

include hp hr in
theorem rotation_conj (k : K) (w : ι → ℝ) :
    Φ (rotation ρ Φ p (k:G) *ᵥ w) = ρ (k:G)⁻¹ * Φ w * ρ k := by
  obtain ⟨u,hu⟩ := hr k w
  rw [rotation_apply,← hu,hp]

include hp hr in
theorem rotation_mul (k l : K) :
    rotation ρ Φ p ((k*l:K):G) = rotation ρ Φ p (l:G) * rotation ρ Φ p (k:G) := by
  apply Matrix.mulVec_injective
  funext w
  rw [← mulVec_mulVec,rotation_apply,rotation_apply,rotation_conj ρ Φ p hp hr]
  simp [mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem rotation_cont (hc : Continuous ρ) : Continuous (rotation ρ Φ p) := by
  change Continuous (fun g : G ↦ (rotation ρ Φ p g : ι → ι → ℝ))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [rotation,LinearMap.toMatrix'_apply,LinearMap.coe_mk,AddHom.coe_mk]
  exact (continuous_apply _).comp (p.continuous.comp
    (((hc.comp continuous_inv).mul continuous_const).mul hc))

include hp hr in
theorem rotation_det [CompactSpace K] (hc : Continuous ρ) (k : K) :
    |(rotation ρ Φ p (k:G)).det| = 1 := by
  let d (k : K) := |(rotation ρ Φ p (k:G)).det|
  have hd : Continuous d :=
    (((rotation_cont ρ Φ p hc).comp continuous_subtypeVal).matrix_det).abs
  have h₁ : d 1 = 1 := by
    have he : rotation ρ Φ p 1 = 1 := by
      apply Matrix.mulVec_injective
      funext w
      rw [rotation_apply,inv_one,map_one,one_mul,mul_one,hp,one_mulVec]
    simp [d,he]
  have hm (u v : K) : d (u*v) = d v * d u := by
    unfold d
    rw [rotation_mul ρ Φ p hp hr,det_mul,abs_mul]
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hd.continuousOn
  have hp : 0 < d a := lt_of_lt_of_le (h₁.symm ▸ one_pos) (ha (mem_univ 1))
  have h (u : K) : d u ≤ 1 := by
    have he : d (u*a) ≤ d a := ha (mem_univ _)
    rw [hm] at he
    exact le_of_mul_le_mul_left (by simpa using he) hp
  refine le_antisymm (h k) ?_
  have he : d k * d k⁻¹ = 1 := by rw [← hm,inv_mul_cancel,h₁]
  exact he ▸ mul_le_of_le_one_right (abs_nonneg _) (h k⁻¹)

end BMSZ.Analysis.Polar
