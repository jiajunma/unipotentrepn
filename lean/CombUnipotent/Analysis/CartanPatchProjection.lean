import CombUnipotent.Analysis.CartanPatchCover

/-!
# A local chart from the differences of matrices and their inverses

If a subspace contains every difference ρ(g) − ρ(g⁻¹), projection
to it along any complement separates group elements near the identity.
This is a first order argument valid for disconnected groups as well.
-/

noncomputable section
namespace BMSZ.Analysis.Polar
open Set Filter Topology

variable {G E B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing B] [NormedAlgebra ℝ B]
  (ρ : G →* B) (hc : Continuous ρ) (hi : Function.Injective ρ)
  (L : E →L[ℝ] B) (P : B →L[ℝ] E) (hp : ∀ u, P (L u) = u)
  (hd : ∀ g, ∃ u, L u = ρ g - ρ g⁻¹)

include hc hi hp hd in
theorem projection_injective : ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ InjOn (P ∘ ρ) U := by
  let Q := (ContinuousLinearMap.id ℝ B) - L.comp P
  let b := fun g : G ↦ ρ g⁻¹
  have hb : Continuous b := hc.comp continuous_inv
  let c := fun p : G × G ↦ ‖Q‖ * (‖1 - b p.1‖ * ‖b p.2‖ + ‖1 - b p.2‖)
  have hcont : Continuous c := by unfold c; fun_prop
  have he : c (1,1) < 2 := by simp [c,b]
  have h₀ : {p | c p < 2} ∈ 𝓝 ((1 : G),1) :=
    (isOpen_lt hcont continuous_const).mem_nhds he
  obtain ⟨S,T,hS,hs,hT,ht,h⟩ := mem_nhds_prod_iff'.mp h₀
  refine ⟨S ∩ T,hS.inter hT,⟨hs,ht⟩,?_⟩
  intro g hg k hk he
  have hsmall : c (g,k) < 2 := h (show (g,k) ∈ S ×ˢ T from ⟨hg.1,hk.2⟩)
  let d := ρ g - ρ k
  have hd₁ : Q d = d := by
    change d - L (P d) = d
    change P (ρ g) = P (ρ k) at he
    have h : P d = 0 := by unfold d; rw [map_sub,he,sub_self]
    rw [h,map_zero,sub_zero]
  have hd₂ : Q (b g - b k) = d := by
    have hq (g : G) : Q (ρ g) = Q (b g) := by
      obtain ⟨u,hu⟩ := hd g
      rw [← sub_eq_zero,← map_sub]
      change Q (ρ g - ρ g⁻¹) = 0
      rw [← hu]
      change L u - L (P (L u)) = 0
      rw [hp,sub_self]
    rw [map_sub,← hq,← hq,← map_sub]
    exact hd₁
  have hd₃ : b g * d * b k = b k - b g := by
    unfold d b
    rw [mul_sub,sub_mul,mul_assoc (ρ g⁻¹) (ρ k),← map_mul ρ g⁻¹ g,← map_mul ρ k k⁻¹,
      inv_mul_cancel,mul_inv_cancel,map_one,one_mul,mul_one]
  have eq : Q ((1 - b g) * d * b k + d * (1 - b k)) = (2:ℝ) • d := by
    have e : (1 - b g) * d * b k + d * (1 - b k) = d + (b g - b k) := by
      rw [← neg_sub (b k) (b g),← hd₃]
      noncomm_ring
    rw [e,map_add,hd₁,hd₂,two_smul]
  by_contra hne
  have hp' : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hne (hi h)))
  have hlt := mul_lt_mul_of_pos_right hsmall hp'
  apply hlt.not_ge
  calc
    2 * ‖d‖ = ‖(2:ℝ) • d‖ := by simp [norm_smul]
    _ = ‖Q ((1 - b g) * d * b k + d * (1 - b k))‖ := congrArg norm eq.symm
    _ ≤ ‖Q‖ * ‖(1 - b g) * d * b k + d * (1 - b k)‖ := Q.le_opNorm _
    _ ≤ ‖Q‖ * ((‖1 - b g‖ * ‖d‖) * ‖b k‖ + ‖d‖ * ‖1 - b k‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_mul_le _ _))
    _ = c (g,k) * ‖d‖ := by simp only [c]; ring

end BMSZ.Analysis.Polar
