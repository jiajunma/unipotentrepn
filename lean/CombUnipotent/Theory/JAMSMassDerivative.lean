import CombUnipotent.Theory.JAMSSuccessiveForms
import CombUnipotent.Theory.JAMSWeakFormDerivative

/-! # The real and imaginary velocities of the mixed coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate

theorem mass_derivative_imag {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s ↦ (f s).im) z.im t := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem mass_derivative_real {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s ↦ (f s).re) z.re t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem mass_diagonal_operator_sum {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F R : Fin p
    → Fin q → Module.End ℂ V) (B : Positive.Form V) (x : V) :
    (B x ((∑ i, ∑ j, F i j * R i j) x)).re = ∑ i, ∑ j, (B x (F i j (R i j x))).re := by
  simp only [LinearMap.sum_apply, map_sum, Complex.re_sum, Module.End.mul_apply]

theorem mass_diagonal_pullback {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin
    q → Module.End ℂ V) (B : Positive.Form V) (x : V) :
    (lowerForm F B x x).re = ∑ i, ∑ j, (B (F i j x) (F i j x)).re := by
  rw [lower_form_apply]
  simp only [Complex.re_sum]

theorem mass_form_derivative {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B :
    Positive.Form V) {U : ℝ → V →L[ℂ] V} {H : Module.End ℂ V} (h : WeakFlow U H) (hu : ∀ v,
    Continuous fun t ↦ U t v) (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) (F : Module.End ℂ V) (hF : Continuous F) (x : V) (t : ℝ) :
    HasDerivAt (fun s ↦ B (U s x) (F (U s x))) (B (H (U t x)) (F (U t x)) + B (U t x) (F (H (U t
      x)))) t := by
  let T : V →L[ℂ] V := ⟨F, hF⟩
  have h0 := weak_form_derivative h hu hc hb (ContinuousLinearMap.id ℂ V) T (U t x) (U t x) 0
  change HasDerivAt (fun s ↦ B (U s (U t x)) (F (U s (U t x))))
    (B (U 0 (H (U t x))) (F (U 0 (U t x))) +
     B (U 0 (U t x)) (F (U 0 (H (U t x))))) 0 at h0
  simp only [h.1] at h0
  have ha := shift_from_zero h0 t
  simp only [← h.2.1, sub_add_cancel] at ha
  exact ha

theorem mass_velocity_real {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (R F :
    Module.End ℂ V) (x : V) :
    (B ((R+F) x) (F x) + B x (F ((R+F) x))).re = (B (R x) (F x)).re + (B (F x) (F x)).re + (B x
      (F (R x))).re + (B x (F (F x))).re := by
  simp only [LinearMap.add_apply, map_add, Complex.add_re]
  ring

theorem mass_velocity_imag {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (R F :
    Module.End ℂ V) (x : V) :
    (B ((Complex.I • (R-F)) x) (F x) + B x (F ((Complex.I • (R-F)) x))).im = -(B (R x) (F x)).re
      + (B (F x) (F x)).re + (B x (F (R x))).re - (B x (F (F x))).re := by
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smulₛₗ, RingHom.id_apply,
    smul_eq_mul, map_sub, Complex.add_im, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

end BMSZ.Theory.Paper.JAMS
