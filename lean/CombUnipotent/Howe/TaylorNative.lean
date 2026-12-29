import CombUnipotent.Howe.TaylorExistence
import CombUnipotent.Howe.TaylorKernel
import CombUnipotent.Howe.RealCharts
import CombUnipotent.Howe.OrbitControl

/-! # Arbitrary order approximation in the chart of a classical cover -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator SchwartzMap

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} (a : SmoothModerate A π)

/-- The average uses the lifted ordered word and the unit window. -/
def native_average (h : ℝ) (φ : 𝓢(Box (rank A), ℂ)) (v : E) : E := by
  have := a.poly
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  exact (Window.unit (coordinates d)).smear a.strong h φ v

/-- For each prescribed order and output seminorm one input seminorm
works for all supported kernels with the indicated moment conditions. -/
theorem native_moment_estimate (q : Seminorm ℂ E) (hq : Continuous q) (m : ℕ) :
    ∃ p : Seminorm ℂ E, Continuous p ∧
      ∀ b : ℝ, 0 < b → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ φ : 𝓢(Box (rank A), ℂ), (∀ x, φ x ≠ 0 → ‖x‖ ≤ b) → Taylor.Moments φ (m+1) →
      ∀ v, q (v - native_average d a h φ v) ≤
        (∫ x, ‖φ x‖) * (p v * (h*b)^(m+1)) := by
  have := a.poly
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  obtain ⟨r,hr⟩ := controlled a q hq
  obtain ⟨D,hd⟩ := (coordinates d).axes.generators a
  obtain ⟨p,hp,h⟩ := kernel_estimate (coordinates d) a.strong hd (controlled a) r m
  refine ⟨p,hp,fun b hb ↦ ?_⟩
  filter_upwards [h b hb] with h hh φ hφ hm v
  exact (hr _).trans (hh φ hφ hm v)

/-- A compact kernel can be fixed before either the seminorm
or the representation is given. -/
theorem moment_approximation (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ φ : 𝓢(Box (rank A), ℂ), (∀ x, φ x ≠ 0 → ‖x‖ ≤ b) ∧ Taylor.Moments φ (m+1) ∧
      ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
        {ρ : A.G →* (F →L[ℂ] F)} (u : SmoothModerate A ρ) (q : Seminorm ℂ F), Continuous q →
        ∃ p : Seminorm ℂ F, Continuous p ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
          ∀ v, q (v - native_average d u h φ v) ≤
            (∫ x, ‖φ x‖) * (p v * (h*b)^(m+1)) := by
  obtain ⟨φ,hφ,hm⟩ := Taylor.kernel_exists (rank A) hb m
  refine ⟨φ,hφ,hm,?_⟩
  intro F _ _ _ _ ρ u q hq
  obtain ⟨p,hp,h⟩ := native_moment_estimate d u q hq m
  exact ⟨p,hp,(h b hb).mono fun _ he ↦ he φ hφ hm⟩

end BMSZ.Howe.Scale
