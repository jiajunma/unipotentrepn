import CombUnipotent.Analysis.CartanTangentArcs

/-! # Inverse differences as coordinates near the identity -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

namespace Frame
variable (T : Frame R m K B)

def chart (g : G) : Space R m := T.read (T.ρ g - T.ρ g⁻¹)

theorem chart_spec (g : G) : T.Φ (T.chart g) = T.ρ g - T.ρ g⁻¹ := by
  obtain ⟨w,hw⟩ := T.span g
  rw [chart,← hw,T.read_apply]

theorem chart_one : T.chart 1 = 0 := by simp [chart]

theorem chart_inv (g : G) : T.chart g⁻¹ = -T.chart g := by
  simp [chart,neg_sub]

variable [IsTopologicalGroup G]

theorem chart_cont : Continuous T.chart :=
  T.read.continuous.comp (T.continuous.sub (T.continuous.comp continuous_inv))

open Topology in
theorem chart_inj : ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ InjOn T.chart U := by
  let b := fun g : G ↦ T.ρ g⁻¹
  have hb : Continuous b := T.continuous.comp continuous_inv
  let c := fun p : G × G ↦ ‖1 - b p.1‖ * ‖b p.2‖ + ‖1 - b p.2‖
  have hcont : Continuous c := by unfold c; fun_prop
  have he : c (1,1) < 2 := by simp [c,b]
  have h₀ : {p | c p < 2} ∈ 𝓝 ((1 : G),1) :=
    (isOpen_lt hcont continuous_const).mem_nhds he
  obtain ⟨S,W,hS,hs,hW,hw,h⟩ := mem_nhds_prod_iff'.mp h₀
  refine ⟨S ∩ W,hS.inter hW,⟨hs,hw⟩,?_⟩
  intro g k₀ k k₁ he
  have hsmall : c (g,k) < 2 := h (show (g,k) ∈ S ×ˢ W from ⟨k₀.1,k₁.2⟩)
  let d := T.ρ g - T.ρ k
  have hd : b g - b k = d := by
    have he' := congrArg T.Φ he
    rw [T.chart_spec,T.chart_spec] at he'
    exact (sub_eq_sub_iff_sub_eq_sub.mp he').symm
  have hd' : b g * d * b k = -d := by
    conv_rhs => rw [← hd,neg_sub]
    unfold d b
    rw [mul_sub,sub_mul,mul_assoc (T.ρ g⁻¹) (T.ρ k),← map_mul T.ρ g⁻¹ g,← map_mul T.ρ k k⁻¹,
      inv_mul_cancel,mul_inv_cancel,map_one,one_mul,mul_one]
  have eq : (1 - b g) * d * b k + d * (1 - b k) = (2:ℝ) • d := by
    rw [two_smul]
    calc
      _ = d - b g * d * b k := by noncomm_ring
      _ = d + d := by rw [hd',sub_neg_eq_add]
  by_contra hne
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hne (T.faithful h)))
  apply (mul_lt_mul_of_pos_right hsmall hp).not_ge
  calc
    2 * ‖d‖ = ‖(2:ℝ) • d‖ := by simp [norm_smul]
    _ = ‖(1 - b g) * d * b k + d * (1 - b k)‖ := congrArg norm eq.symm
    _ ≤ (‖1 - b g‖ * ‖d‖) * ‖b k‖ + ‖d‖ * ‖1 - b k‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_mul_le _ _))
    _ = c (g,k) * ‖d‖ := by simp only [c]; ring

end Frame
end BMSZ.Analysis.Polar.Tangent
