import CombUnipotent.Theory.GoodIntegralJetNorm

/-! # The compact-open seminorm bound for differences of slopes -/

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

theorem slope_bound (w : W) (d : Axis H) (v : ℝ → Polar P.p →ᵇ C(K,ℂ))
    (he : ∀ t l k, v t l k = h.functional P.directions l.ev (P.base k) (M.R (d.val t) w))
    (n m : ℕ) :
    h.norm P (delta (fun t ↦ M.R (d.val t) w) n - delta (fun t ↦ M.R (d.val t) w) m)
      ≤ ‖delta v n - delta v m‖ := by
  rw [norm,Seminorm.iSup_apply (h.bounded P)]
  apply Real.iSup_le _ (norm_nonneg _)
  rintro ⟨k,l⟩
  let L := h.functional P.directions l.ev (P.base k)
  let a := fun t ↦ M.R (d.val t) w
  change ‖L (delta a n - delta a m)‖ ≤ _
  have hd (q : ℕ) : L (delta a q) = delta v q l k := by
    simp only [delta,map_smul,map_sub,smul_apply,sub_apply,he]
    rfl
  rw [map_sub,hd,hd]
  exact ((delta v n - delta v m : Polar P.p →ᵇ C(K,ℂ)) l |>.norm_coe_le_norm k).trans
    ((delta v n - delta v m).norm_coe_le_norm l)

end SmoothSection
end Directional.Profile

end BMSZ.Theory.GoodIntegral
