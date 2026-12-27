import CombUnipotent.Analysis.SymplecticGrowthLift
import CombUnipotent.Theory.PacketDet

/-! # Uniform moderate growth on open quotients -/

noncomputable section

namespace BMSZ.Theory.GoodGrowth
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open Analysis.QuotientDual Analysis.Symplectic.RadialGrowth
open Topology

variable {G E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [PolynormableSpace ℂ F] {w : G → ℝ} {a : G → E →L[ℂ] E} {b : G → F →L[ℂ] F}

/-- The exponent is uniform in the vector on the quotient. The source
seminorm need not descend, since openness yields a smaller quotient
neighbourhood on which representatives can be chosen. -/
theorem transfer (hw : ∀ g, 0 < w g) (h : Uniform w a) (f : E →L[ℂ] F)
    (ho : IsOpenMap f) (he : ∀ g x, f (a g x) = b g (f x)) : Uniform w b := by
  intro p hp
  obtain ⟨k,r,hr,hb⟩ := h (p.comp f.toLinearMap) (hp.comp f.continuous)
  have hm : f '' r.ball 0 1 ∈ 𝓝 (0 : F) := by
    rw [← map_zero f]
    exact ho.image_mem_nhds (r.ball_mem_nhds hr zero_lt_one)
  obtain ⟨q,hq,hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ F).mem_iff.mp hm
  refine ⟨k,q,hq,fun g x ↦ ?_⟩
  have hw' := pow_pos (hw g) k
  rw [mul_comm,← div_le_iff₀ hw']
  by_contra! hh
  let d := p (b g x) / w g ^ k
  have hd : 0 < d := (apply_nonneg q x).trans_lt hh
  let c : ℂ := (d : ℂ)⁻¹
  have hc : ‖c‖ = d⁻¹ := by
    rw [show c = (d : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hd.le]
  have hx : c • x ∈ q.ball 0 1 := by
    rw [q.mem_ball_zero,map_smul_eq_mul,hc,inv_mul_lt_one₀ hd]
    exact hh
  obtain ⟨y,hy,ey⟩ := hsub hx
  have hlt : p (f (a g y)) < w g ^ k :=
    (hb g y).trans_lt (mul_lt_of_lt_one_right hw' (r.mem_ball_zero.mp hy))
  rw [he,ey,map_smul,map_smul_eq_mul,hc,inv_mul_lt_iff₀ hd,
    show d = p (b g x) / w g ^ k from rfl,div_mul_cancel₀ _ hw'.ne'] at hlt
  exact (lt_irrefl _ hlt)

end BMSZ.Theory.GoodGrowth
