import CombUnipotent.Theory.GoodIntegralJetRaw

/-! # Uniform bounds on translated scalar measurements -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional.Profile

variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
open scoped ContDiff
open BoundedContinuousFunction

variable {G H E F : Type} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

namespace SmoothSection
variable {M} (h : SmoothSection M)
  {K : Type} [TopologicalSpace K] [CompactSpace K] (P : Probe M K)

theorem bounded : BddAbove (Set.range (h.bound P)) := by
  rw [Seminorm.bddAbove_range_iff]
  intro w
  have u : Schwartz.Word (fun _ : ℝ ↦ P.base) := .compact P.base P.continuous
  obtain ⟨v,_,he⟩ := (h w P.p P.hp).jets P.directions u
    (Schwartz.Word.compact (fun _ ↦ 1) continuous_const)
  refine ⟨‖v 0‖,?_⟩
  rintro _ ⟨⟨k,l⟩,rfl⟩
  change ‖jet P.directions (sample M w l.ev) (P.base k)‖ ≤ _
  have he' := he 0 l k
  simp only [mul_one] at he'
  rw [← he']
  exact ((v 0 l).norm_coe_le_norm k).trans ((v 0).norm_coe_le_norm l)

variable (hr : ∀ g y, M.b g y = y * g)

include hr in
theorem path (w : W) (d : Axis H) :
    ∃ v : ℝ → Polar P.p →ᵇ C(K,ℂ), ContDiff ℝ ∞ v ∧
      ∀ t l k, v t l k = h.functional P.directions l.ev (P.base k) (M.R (d.val t) w) := by
  have u : Schwartz.Word (fun _ : ℝ ↦ P.base) := .compact P.base P.continuous
  obtain ⟨v,hv,he⟩ := (h w P.p P.hp).jets P.directions u
    (Schwartz.Word.line d.val d.prop (ContinuousLinearMap.id ℝ ℝ))
  refine ⟨v,hv,fun t l k ↦ ?_⟩
  rw [he]
  change _ = jet P.directions (sample M (M.R (d.val t) w) l.ev) (P.base k)
  unfold sample
  simp only [M.rightW,hr,ContinuousLinearMap.id_apply]

end SmoothSection
end Directional.Profile

end BMSZ.Theory.GoodIntegral
