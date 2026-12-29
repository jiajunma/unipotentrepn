import CombUnipotent.Theory.WavefrontExponentialGraded

/-! # The opposite radical and the modular determinant -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
open Module LinearMap
open scoped Classical

variable {U L W : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem det_paired (e : W ≃ₗ[ℝ] Module.Dual ℝ U)
    (d : Module.End ℝ W) (g : Module.End ℝ U)
    (h : ∀ y u, e (d y) u = e y (g u)) :
    LinearMap.det d = LinearMap.det g := by
  have he : e.conj d = g.dualMap := by
    ext t u
    change e (d (e.symm t)) u = t (g u)
    rw [h,LinearEquiv.apply_symm_apply]
  rw [← LinearMap.det_dualMap g, ← he]
  exact (LinearMap.det_conj d e).symm

theorem Graded.modular {f : Module.End ℝ (U × L × W)} {a : Module.End ℝ U}
    {b : Module.End ℝ L} {d : Module.End ℝ W} (h : Graded f a b d)
    (e : W ≃ₗ[ℝ] Module.Dual ℝ U) (g : Module.End ℝ U)
    (he : ∀ y u, e (d y) u = e y (g (a u))) :
    |LinearMap.det f| =
      |LinearMap.det g| * |LinearMap.det b| * |LinearMap.det a|^2 := by
  rw [h.determinant, det_paired e d (g ∘ₗ a) he, det_comp, abs_mul, abs_mul, abs_mul]
  ring

end BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
