import CombUnipotent.Analysis.OpenCellGeometryKernelShift
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Uniform seminorm bounds from bounds under individual functionals -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

variable {ι : Type*}

theorem norm_bound {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℂ D] (u : ι → D)
    (h : ∀ L : D →L[ℂ] ℂ, ∃ C : ℝ, ∀ i, ‖L (u i)‖ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C := by
  let ev := NormedSpace.inclusionInDoubleDualLi ℂ (E := D)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun i ↦ ev (u i)) h
  exact ⟨C,fun i ↦ (ev.norm_map (u i)).symm.le.trans (hC i)⟩

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem polar_bound (p : Seminorm ℂ E) (u : ι → E)
    (h : ∀ L : E →ₗ[ℂ] ℂ, ∀ c : ℝ, (∀ x, ‖L x‖ ≤ c * p x) →
      ∃ C : ℝ, ∀ i, ‖L (u i)‖ ≤ C) :
    ∃ C : ℝ, ∀ i, p (u i) ≤ C := by
  let := p.toSeminormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun a x ↦ le_of_eq (map_smul_eq_mul p a x) }
  exact norm_bound u (fun L ↦ h L.toLinearMap ‖L‖ L.le_opNorm)

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem weak_bound (u : ι → E)
    (h : ∀ L : E →L[ℂ] ℂ, ∃ C : ℝ, ∀ i, ‖L (u i)‖ ≤ C)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ C : ℝ, ∀ i, p (u i) ≤ C := by
  apply polar_bound
  intro L c hc
  have hL : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,map_zero,tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hc
      ((continuous_const.mul hp).tendsto' _ _ (by simp))
  exact h ⟨L,hL⟩

theorem rapid_of_weak (u : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ L : E →L[ℂ] ℂ, ∃ C : ℝ, ∀ i, w i * ‖L (u i)‖ ≤ C)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ C : ℝ, ∀ i, w i * p (u i) ≤ C := by
  let v (i) := (w i : ℂ) • u i
  have hn (i) : ‖(w i : ℂ)‖ = w i := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hw _).le]
  have h₁ (L : E →L[ℂ] ℂ) : ∃ C : ℝ, ∀ i, ‖L (v i)‖ ≤ C := by
    simpa only [v,map_smul,norm_smul,hn] using h L
  simpa only [v,map_smul_eq_mul,hn] using weak_bound v h₁ p hp

end BMSZ.Analysis.OpenCell.Kernel
