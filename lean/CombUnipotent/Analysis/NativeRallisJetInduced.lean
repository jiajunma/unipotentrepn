import CombUnipotent.Analysis.NativeRallisJetFactors
import CombUnipotent.Analysis.NativeRallisJetCompact

/-! # Continuous norm with a translation estimate for normalized induction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
open Induction Induction.Packing
variable {G H S X : Type} [Group G] [Group H] [Group S] [Group X]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace S]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X] [CompactSpace X]
  {U D : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {κ : X →* H} {θ : S → ℂ}

variable [NormalSpace H] [ParacompactSpace H] [WeaklyLocallyCompactSpace H]
  {E F W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {π : G →* (E →L[ℂ] E)} {M : Induction.Model H H F W 1 π}

theorem induced (K : Picture M X)
    (Q : Gram.Parabolic ι η κ) (Y : Blocks A B ι η)
    (hA : IsProperMap (graph A)) (hB : Continuous (graph B))
    (hi : Continuous ι) (hk : Continuous κ) (hη : IsProperMap η) (ht : Continuous θ)
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y) (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, K.base k = κ k)
    (he : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : ∀ x, p.p x = 0 → x = 0) :
    ∃ q : BMSZ.Howe.Scale.Controlled M.target, ∀ w, q.p w = 0 → w = 0 := by
  apply controlled_picture M.target K.ev K.continuous_ev K.detect p.p p.cont hp
  intro D hD
  have hD' : IsCompact ((fun z : X × H ↦ κ z.1 * z.2) '' (Set.univ ×ˢ D)) :=
    (isCompact_univ.prod hD).image ((hk.comp continuous_fst).mul continuous_snd)
  obtain ⟨C,hC,hC'⟩ := bounded_factors Y hA hB hi hk hη ht hD' p.cost p.continuous
  refine ⟨C,hC,fun h hh w t ht' hx x ↦ ?_⟩
  have hv (g : G) (y : H) : M.fib.ev (ι g * y) w.val = π g (M.fib.ev y w.val) := by
    rw [← w.property g,M.fib.action,hl,map_inv,inv_mul_cancel_left]
    conv_rhs => rw [w.property g]
    simp
  have hw (s : S) (y : H) : M.fib.ev (η s * y) w.val = θ s • M.fib.ev y w.val := by
    simpa only [map_inv,inv_mul_cancel_left] using (he w s (η s*y)).symm
  change p.p (M.fib.ev (K.base x) (M.R h w.val)) ≤ _
  obtain ⟨g,k,s,hg⟩ := Q.factor (κ x*h)
  rw [M.rightW,hr,hb,hg,hw,hv,map_smul_eq_mul]
  have hm := hC' g s k ⟨(x,h),⟨Set.mem_univ x,hh⟩,hg⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hm ht')
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (p.bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (p.pos _).le)
  rw [← hb]
  exact hx k

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
