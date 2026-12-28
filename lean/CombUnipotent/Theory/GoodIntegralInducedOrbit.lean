import CombUnipotent.Theory.GoodIntegralJetCauchy
import CombUnipotent.Theory.GoodIntegralJetMatrix

/-! # Continuity of right translation in the compact-open jet topology -/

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
  {K : Type} [TopologicalSpace K] [CompactSpace K] {I : Type} (P : I → Probe M K)
  (hr : ∀ g y, M.b g y = y * g)
  (ht : WithSeminorms (fun i ↦ h.norm (P i)))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → H}

include hr ht in
theorem in_chart (hu : Extension.Product {d | Direction d} u) (w : W) :
    Continuous (fun x ↦ M.R (u x) w) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt,ht.tendsto_nhds]
  intro i ε hε
  let Q := P i
  have hb : Schwartz.Word (fun _ : V ↦ Q.base) := .compact Q.base Q.continuous
  have ha : Schwartz.Word (fun z ↦ fun _ : K ↦ u z) :=
    (compact_word hu).change (ContinuousLinearMap.id ℝ V) (continuous_const (y := ()))
  obtain ⟨v,hv,he⟩ := (h w Q.p Q.hp).jets Q.directions hb ha
  have ev (x : V) (l : Polar Q.p) (k : K) :
      v x l k = h.functional Q.directions l.ev (Q.base k) (M.R (u x) w) := by
    rw [he]
    change _ = jet Q.directions (sample M (M.R (u x) w) l.ev) (Q.base k)
    unfold sample
    simp only [M.rightW,hr]
  filter_upwards [(hv.continuous.tendsto y).eventually (Metric.ball_mem_nhds _ hε)]
    with x hx
  rw [dist_eq_norm] at hx
  apply lt_of_le_of_lt _ hx
  rw [norm,Seminorm.iSup_apply (h.bounded (P i))]
  apply Real.iSup_le _ (norm_nonneg _)
  rintro ⟨k,l⟩
  let L := h.functional Q.directions l.ev (Q.base k)
  change ‖L (M.R (u x) w - M.R (u y) w)‖ ≤ _
  rw [map_sub]
  dsimp only [L]
  rw [← ev x l k,← ev y l k]
  exact ((v x - v y : Polar Q.p →ᵇ C(K,ℂ)) l |>.norm_coe_le_norm k).trans
    ((v x - v y).norm_coe_le_norm l)

end SmoothSection
end Directional.Profile
end BMSZ.Theory.GoodIntegral
