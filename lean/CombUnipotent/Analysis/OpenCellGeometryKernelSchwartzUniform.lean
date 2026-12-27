import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzIntegral

/-! # From pointwise scalar decay to continuous seminorm estimates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing

variable {G U X F I : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [BarrelledSpace ℂ F] {A : G → U →L[ℝ] U}

open scoped NNReal

theorem uniform {L : G → X → F →L[ℂ] ℂ} (n : ℕ)
    (h : ∀ f, ∃ C : ℝ, ∀ g x, height A g ^ n * ‖L g x f‖ ≤ C) :
    ∃ p : Seminorm ℂ F, Continuous p ∧ ∀ g x f,
      ‖L g x f‖ ≤ p f * (height A g ^ n)⁻¹ := by
  let P (z : G × X) : Seminorm ℂ F :=
    (normSeminorm ℂ ℂ).comp (((height A z.1 ^ n : ℝ) : ℂ) • (L z.1 z.2).toLinearMap)
  have he (z : G × X) (f : F) : P z f = height A z.1 ^ n * ‖L z.1 z.2 f‖ := by
    change ‖((height A z.1 ^ n : ℝ) : ℂ) • L z.1 z.2 f‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (pow_pos (height_pos _ _) _).le]
  have hc (z) : Continuous (P z) := by
    rw [funext (he z)]
    exact continuous_const.mul (L z.1 z.2).continuous.norm
  have hb : BddAbove (Set.range P) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C,hC⟩ := h f
    exact ⟨C,by rintro _ ⟨z,rfl⟩; exact (he z f).trans_le (hC z.1 z.2)⟩
  refine ⟨⨆ z, P z,?_,fun g x f ↦ ?_⟩
  · rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup P hc hb
  rw [le_mul_inv_iff₀ (pow_pos (height_pos _ _) _),mul_comm]
  exact (he (g,x) f).symm.trans_le ((le_ciSup hb (g,x)) f)

theorem simultaneous {L : I → G → X → F →L[ℂ] ℂ}
    (h : ∀ i (n : ℕ) f, ∃ C : ℝ, ∀ g x, height A g ^ n * ‖L i g x f‖ ≤ C)
    (s : Finset I) :
    ∃ u : G → F → ℝ, (∀ g f, 0 ≤ u g f) ∧
      (∀ i ∈ s, ∀ g x f, ‖L i g x f‖ ≤ u g f) ∧
      ∀ n : ℕ, ∃ p : Seminorm ℂ F, Continuous p ∧
        ∀ g f, u g f ≤ p f * (height A g ^ n)⁻¹ := by
  let d (g : G) (z : s × X) := L z.1.val g z.2
  have hv (n : ℕ) (f) : ∃ C : ℝ, ∀ g z, height A g ^ n * ‖d g z f‖ ≤ C := by
    choose c hc using fun i : s ↦ h i.val n f
    obtain ⟨C,hC⟩ := Finite.bddAbove_range c
    exact ⟨C,fun g z ↦ (hc z.1 g z.2).trans (hC (Set.mem_range_self z.1))⟩
  choose p hp hu using fun n ↦ uniform n (hv n)
  let q (g : G) (z : s × X) := (normSeminorm ℂ ℂ).comp (d g z).toLinearMap
  have hb (g) : BddAbove (Set.range (q g)) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    exact ⟨_,by rintro _ ⟨z,rfl⟩; exact hu 0 g z f⟩
  refine ⟨fun g ↦ (⨆ z, q g z : Seminorm ℂ F),fun _ _ ↦ apply_nonneg _ _,?_,
    fun n ↦ ⟨p n,hp n,fun g f ↦ ?_⟩⟩
  · intro i hi g x f
    exact (le_ciSup (hb g) (⟨i,hi⟩,x)) f
  dsimp only
  rw [Seminorm.iSup_apply (hb g)]
  exact Real.iSup_le (fun z ↦ hu n g z f)
    (mul_nonneg (apply_nonneg _ _) (inv_nonneg.mpr (pow_pos (height_pos _ _) _).le))

end Packing
end BMSZ.Analysis.OpenCell.Induction
