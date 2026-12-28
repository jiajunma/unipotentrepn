import CombUnipotent.Theory.GoodIntegralSchwartzGraph
import CombUnipotent.Theory.GoodIntegralSchwartzControl

/-! # A continuous majorant for each weighted family -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : G →* (W →L[ℝ] W)}
  {D : Set (ℝ → G)} {a : E → K → G}

omit [IsTopologicalGroup G] in
theorem translated_bound (z : jets (size B) D) (w : List ↥D) (n : ℕ) (g h : G) :
    ‖(size B g : ℂ)^n * z.val w 0 (g⁻¹*h)‖ ≤ (size B h)^n * ‖z.val w n‖ := by
  have he : size B g ≤ size B h * size B (g⁻¹*h)⁻¹ := by
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using size_mul B h (g⁻¹*h)⁻¹
  have hb := (z.val w n).norm_coe_le_norm (g⁻¹*h)
  rw [z.prop.1 w n _,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (size_pos _ _).le] at hb
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (size_pos _ _).le]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (size_pos _ _).le he n) (norm_nonneg _)) ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (size_pos _ _).le _)

theorem majorant (hB : Continuous B) (ha : Word a) (z : jets (size B) D)
    (w : List ↥D) (n : ℕ) :
    ∃ U : E → G →ᵇ C(K,ℂ), Controlled U ∧
      ∀ x g k, U x g k = (size B g : ℂ)^n * z.val w 0 (g⁻¹ * a x k) := by
  have hs : Continuous (size B) := by
    unfold size Kernel.wt Packing.graph
    exact continuous_const.add (hB.prodMk (hB.comp continuous_inv)).norm
  let F : C(E × K,ℝ) := ⟨fun p ↦ (size B (a p.1 p.2))^n * ‖z.val w n‖,
    ((hs.comp ha.continuous).pow n).mul continuous_const⟩
  let v (x : E) : C(G × K,ℂ) :=
    ⟨fun p ↦ (size B p.1 : ℂ)^n * z.val w 0 (p.1⁻¹ * a x p.2),
      (((hs.comp continuous_fst).ofReal).pow n).mul
        ((z.val w 0).continuous.comp (continuous_fst.inv.mul
          (ha.continuous.comp (continuous_const.prodMk continuous_snd))))⟩
  have hb (x g) : ‖(v x).curry g‖ ≤ ‖F.curry x‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k ↦
      (translated_bound z w n g (a x k)).trans ?_
    exact (le_abs_self (F.curry x k)).trans ((F.curry x).norm_coe_le_norm k)
  exact ⟨fun x ↦ ofNormedAddCommGroup _ (v x).curry.continuous ‖F.curry x‖ (hb x),
    ⟨_,F.curry.continuous.norm,fun x ↦ (BoundedContinuousFunction.norm_le
      (norm_nonneg _)).mpr (hb x)⟩,fun _ _ _ ↦ rfl⟩

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
