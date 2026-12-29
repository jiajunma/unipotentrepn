import CombUnipotent.Symmetric.MarkedTestCurveValues
import CombUnipotent.Symmetric.MarkedTestCurveLinear
import CombUnipotent.Symmetric.MarkedFieldProducts

/-! # A complex derivative tested on the two real velocities at the identity -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped Manifold LieGroup ContDiff

variable {A B : SmoothGroup} {p : ℂ → A.G} {X Y : A.lie}

/-- The velocities are prescribed only on real smooth tests. -/
def ComplexTestCurve (p : ℂ → A.G) (X Y : A.lie) : Prop :=
  p 0 = 1 ∧ ∀ u : A.Test, ∃ D : ℂ →L[ℝ] ℝ,
    HasFDerivAt (fun t ↦ u (p t)) D 0 ∧ D 1 = X u 1 ∧ D Complex.I = Y u 1

theorem map_test_curve (r : SmoothGroup.Map A B) (h : ComplexTestCurve p X Y) :
    ComplexTestCurve (fun t ↦ r.hom (p t)) (r.diff X) (r.diff Y) := by
  refine ⟨(congrArg r.hom h.1).trans (map_one r.hom), fun u ↦ ?_⟩
  obtain ⟨D, hd, hx, hy⟩ := h.2 (u.comp ⟨r.hom, r.smooth⟩)
  obtain ⟨ht, h₁⟩ := map_test_velocity r X p 1 u D hd hx
  exact ⟨D, ht, h₁, (map_test_velocity r Y p Complex.I u D hd hy).2⟩

theorem real_coefficient_velocities (h : ComplexTestCurve p X Y) {f : A.G → ℂ}
    {z w : ℂ} (hx : A.Differential X f z) (hy : A.Differential Y f w) :
    ∃ F : ℂ →L[ℝ] ℂ, HasFDerivAt (fun t ↦ f (p t)) F 0 ∧ F 1 = z ∧ F Complex.I = w := by
  obtain ⟨u, v, hf, rfl⟩ := hx
  obtain ⟨D, hd, hx₁, hy₁⟩ := h.2 u
  obtain ⟨E, he, hx₂, hy₂⟩ := h.2 v
  refine ⟨Complex.ofRealCLM.comp D + Complex.I • (Complex.ofRealCLM.comp E), ?_, ?_, ?_⟩
  · simp_rw [hf]
    exact complex_test_join (real_test_cast hd) (real_test_cast he)
  · rw [complex_test_apply, hx₁, hx₂]
  · rw [complex_test_apply, hy₁, hy₂, differential_test_value hy hf]

theorem coefficient_derivative_iff (h : ComplexTestCurve p X Y) {f : A.G → ℂ}
    {z w : ℂ} (hx : A.Differential X f z) (hy : A.Differential Y f w) (d : ℂ) :
    HasDerivAt (fun t ↦ f (p t)) d 0 ↔ z = d ∧ w = Complex.I * d := by
  obtain ⟨F, hr, h₁, h₂⟩ := real_coefficient_velocities h hx hy
  rw [← h₁, ← h₂]
  refine ⟨real_derivative_values hr, fun hs ↦ complex_of_real_derivative hr ?_⟩
  intro t
  rw [complex_real_expansion, hs.1, hs.2, complex_times_scalar]

end BMSZ.Counting.Symmetric.Marked.Cartan
