import CombUnipotent.Analysis.OpenCellCompactFiberFlag

/-! # Descent of the cross-distance between compact dual sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H S L : Type*} [Group G] [Group H] [Group S] [Group L]
  {ι : G →* H} {η : S →* H} {i₁ : L →* G} {θ θ' : S → ℂ}
  {E U Q : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [ContinuousConstSMul ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [ContinuousConstSMul ℂ U]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {χ : G →* ℂ} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}

theorem fibre_distance (hχ : ∀ g, χ g * χ g = 1)
    (hj : ∀ l x, ‖j (ρ (i₁ l) x)‖ = ‖j x‖)
    (hv : ∀ l y, ‖v (σ (i₁ l) y)‖ = ‖v y‖)
    (he : ∀ l x y, ⟪v (σ (i₁ l) y),j (ρ (i₁ l) x)⟫_ℂ = ⟪v y,j x⟫_ℂ)
    (l : L) (x : E) (y : U) :
    dist (v ((χ (i₁ l) • σ (i₁ l)) y)) (j ((χ (i₁ l) • ρ (i₁ l)) x)) =
      dist (v y) (j x) := by
  have hn := quadratic_unitary _ hχ (i₁ l)
  have hstar : starRingEnd ℂ (χ (i₁ l)) = χ (i₁ l) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hχ _))
    rw [hχ,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]
  change dist (v (χ (i₁ l) • σ (i₁ l) y)) (j (χ (i₁ l) • ρ (i₁ l) x)) = _
  rw [map_smulₛₗ,map_smul,hstar,dist_smul₀,hn,one_mul]
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hj,hv,he]

theorem representative_distance
    (h : ∀ l x y,
      dist (v ((χ (i₁ l) • σ (i₁ l)) y)) (j ((χ (i₁ l) • ρ (i₁ l)) x)) =
      dist (v y) (j x))
    (a : H → E) (b : H → U)
    (ha : ∀ s y, θ s • a (η s⁻¹ * y) = a y)
    (hb : ∀ s y, θ' s • b (η s⁻¹ * y) = b y)
    (ha' : ∀ g y, (χ g • ρ g) (a (ι g⁻¹ * y)) = a y)
    (hb' : ∀ g y, (χ g • σ g) (b (ι g⁻¹ * y)) = b y)
    {x y : H} {l s} (he : x = η s⁻¹ * (ι (i₁ l)⁻¹ * y))
    (ht : ‖θ s‖ = 1 ∧ starRingEnd ℂ (θ' s) = θ s) :
    dist (v (b x)) (j (a x)) = dist (v (b y)) (j (a y)) := by
  have e := h l (a (ι (i₁ l)⁻¹ * y)) (b (ι (i₁ l)⁻¹ * y))
  rw [ha',hb',← ha s (ι _ * _),← hb s (ι _ * _)] at e
  rw [e]
  simp only [he,map_smulₛₗ,RingHom.id_apply,ht.2,dist_smul₀,ht.1,one_mul]
end Compact
end BMSZ.Analysis.OpenCell
