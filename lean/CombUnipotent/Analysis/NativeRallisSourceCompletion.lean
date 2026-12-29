import CombUnipotent.Analysis.PositiveCompletion
import CombUnipotent.Analysis.NativeRallisSourceDualForm

/-! # Completion in the chosen source norm -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive UniformSpace OpenCell.Closure
open scoped InnerProductSpace

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {p : Seminorm ℂ E} {J : Form E}

theorem complete_form (hj : ∀ x, J x x = ↑((p x)^2)) (hi : ∀ x, p x = 0 → x = 0) :
    Nonempty (UnitaryForm.Space J) := by
  have hn (x : E) : Nonnegative (J x x) := by
    rw [hj]
    exact ⟨sq_nonneg _,rfl⟩
  let core : InnerProductSpace.Core ℂ E := {
    toCore := preInner hn
    definite := by
      intro x hx
      change J x x = 0 at hx
      rw [hj,Complex.ofReal_eq_zero] at hx
      exact hi x (sq_eq_zero_iff.mp hx) }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore core.toCore
  refine ⟨⟨Completion E,Completion.toComplₗᵢ.toLinearMap,Completion.denseRange_coe,?_⟩⟩
  exact fun x y ↦ Completion.inner_coe (𝕜 := ℂ) x y

variable [UniformSpace E] [IsUniformAddGroup E]

theorem realize_norm (hf : HasForm p) (hc : Continuous p) (hi : ∀ x, p x = 0 → x = 0) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q) (_ : CompleteSpace Q)
      (j : E →L[ℂ] Q), Function.Injective j ∧ DenseRange j ∧ normA j = p := by
  obtain ⟨J,hj⟩ := hf
  obtain ⟨D⟩ := complete_form hj hi
  have he (x) : ‖D.embed x‖ = p x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (apply_nonneg _ _)).mp
    rw [D.norm,hj,Complex.ofReal_re]
  have hcont : Continuous D.embed := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    change Tendsto (fun x ↦ ‖D.embed x‖) (𝓝 0) (𝓝 0)
    simp_rw [he]
    simpa only [map_zero] using hc.tendsto 0
  let j : E →L[ℂ] D.H := ⟨D.embed,hcont⟩
  refine ⟨D.H,D.normed,D.ip,D.complete,j,?_,D.dense,Seminorm.ext he⟩
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  exact hi x ((he x).symm.trans (norm_eq_zero.mpr hx))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
