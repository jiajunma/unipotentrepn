import CombUnipotent.Theory.WavefrontExponentialGraded

/-! # The powers inducing the exponential derivatives on the three blocks -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
open Module LinearMap
open scoped Classical

variable {U L W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup L] [Module ℝ L]
    [AddCommGroup W] [Module ℝ W]

variable {f : Module.End ℝ (U × L × W)} {a : Module.End ℝ U}
    {b : Module.End ℝ L} {d : Module.End ℝ W}

theorem Graded.mul {g : Module.End ℝ (U × L × W)}
    {v : Module.End ℝ U} {m : Module.End ℝ L} {w : Module.End ℝ W}
    (h : Graded f a b d) (j : Graded g v m w) :
    Graded (f*g) (a*v) (b*m) (d*w) where
  radical u := by simp only [mul_apply_eq_comp, j.radical, h.radical]
  levi y := by
    have he : g (0,y,0) = ((g (0,y,0)).1,m y,0) := Prod.ext rfl (j.levi y)
    rw [mul_apply_eq_comp,he,h.levi_apply]
    rfl
  opposite z := by
    rw [mul_apply_eq_comp]
    exact (h.last _ _ _).trans (congrArg d (j.opposite z))

theorem Graded.pow (h : Graded f a b d) (j : ℕ) :
    Graded (f^j) (a^j) (b^j) (d^j) := by
  induction j with
  | zero => simp only [pow_zero]; exact ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  | succ j ih => simpa only [pow_succ] using ih.mul h

end BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
