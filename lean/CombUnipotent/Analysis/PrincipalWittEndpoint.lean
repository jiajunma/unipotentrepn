import CombUnipotent.Analysis.PrincipalWittVacuum
import CombUnipotent.Analysis.HeisenbergEndpoint

/-! # The actual endpoint integrals of the plane pair -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary BMSZ.Analysis.Positive.Rallis

theorem sp_zero : spCoord.coord 1 = 0 := funext fun _ ↦ sp.radial_one
theorem orth_zero : orthCoord.coord 1 = 0 := funext fun _ ↦ orth.radial_one

abbrev Frames {J : Type*} [TopologicalSpace J] (W : Oscillator (Sp × Ostar) 8) :=
  Oscillator.CartanFrames J W 2 0 0 (spCoord.coord ∘ Prod.fst) (orthCoord.coord ∘ Prod.snd)

variable {J : Type*} [TopologicalSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W) (hv : Vacuum.Spherical W.vacuum)

include D

theorem absolute_failure :
    ¬ Integrable (fun p : Sp × Ostar ↦ W.vacuum p * W.vacuum (p.1,1)) (ds.prod dh) :=
  no_absolute spCoord orthCoord (sp.scale_pos _ _) (orth.scale_pos _ _)
    (sp.inner_meas _ _) (orth.outer_meas _ _) D orth_zero

include hv

theorem product_exact (g : Sp) (h : Ostar) :
    W.vacuum (g,h) * W.vacuum (g,1) = (oppositeTerm spCoord orthCoord (g,h) : ℂ) := by
  have he (p : Sp × Ostar) := (hv.cartanValue D.value p).rank_one
  rw [he,he]
  simp only [Function.comp_apply,orth_zero,Pi.zero_apply,oppositeTerm,profile,
    Complex.ofReal_mul,one_mul]

theorem fubini_failure :
    (∀ g, Integrable (fun h ↦ W.vacuum (g,h) * W.vacuum (g,1)) dh) ∧
    (∀ h, Integrable (fun g ↦ W.vacuum (g,h) * W.vacuum (g,1)) ds) ∧
    (¬ Integrable (fun g ↦ ∫ h, W.vacuum (g,h) * W.vacuum (g,1) ∂dh) ds) ∧
    (¬ Integrable (fun h ↦ ∫ g, W.vacuum (g,h) * W.vacuum (g,1) ∂ds) dh) := by
  simp_rw [product_exact D hv]
  have he (g : Sp) : (∫ h, oppositeTerm spCoord orthCoord (g,h) ∂dh) = outer spCoord orthCoord g :=
    integral_mul_const (secondTerm (spCoord.coord g 0)) (firstTerm orthCoord (spCoord.coord g 0))
  simp_rw [integral_complex_ofReal,he]
  refine ⟨fun g ↦ ?_,fun h ↦ (both_orders.2.1 h).ofReal,?_,?_⟩
  · exact ((both_orders.1 (spCoord.coord g 0)).mul_const (secondTerm (spCoord.coord g 0))).ofReal
  · intro hi
    exact both_orders.2.2.1 (by simpa using hi.re)
  · intro hi
    exact both_orders.2.2.2 hi.re

theorem direct [CompactSpace J] :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 8))) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W.coeff (1,h)) p q c), 0 < c ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (W.move.left g))
        spCoord.coord 2 η (sp.xi (dk .symplectic)))} (-1) := by
  refine Plane.forward sp orth (dk .symplectic) (dk .orthogonal) ds dh (J := J) W.move ?_ ?_
    (Vacuum.vector 8) (Vacuum.vector 8) hv D.value
  · convert D.chart using 1 <;> rfl
  · exact fun u v ↦ ((W.coeff_continuous u v).comp
      (continuous_const.prodMk continuous_id)).measurable

end BMSZ.Analysis.Principal.Model.QMat
