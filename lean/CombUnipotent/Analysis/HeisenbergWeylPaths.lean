import CombUnipotent.Analysis.HeisenbergWeylTests
import CombUnipotent.Analysis.OpenCellClosureTensorDeriv

/-! # Smooth displacement paths and their infinitesimal commutation relation -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel Real Filter
open scoped SchwartzMap ContDiff InnerProductSpace

variable {l : ℕ}

/-- A real direction in the Fourier dual of the displacement space. -/
def path (w : HilbertPlane l) (t : ℝ) := displacement (turn (t • w))

theorem path_zero (w : HilbertPlane l) : path w 0 = 1 := by
  simp [path,turn,displacement]
  rfl

theorem path_smooth (w : HilbertPlane l) :
    ContDiff ℝ ∞ (fun t ↦ (coordinates l).symm (path w t)) := by
  have ht (t : ℝ) : turn (t • w) = t • turn w := by
    ext <;> simp [turn]
  simp only [path,ht,coordinates,Equiv.coe_fn_symm_mk,displacement,Prod.smul_fst,
    Prod.smul_snd,map_smul,smul_dot]
  unfold dot
  fun_prop

theorem inverse_smooth (w : HilbertPlane l) :
    ContDiff ℝ ∞ (fun t ↦ (coordinates l).symm (path w t)⁻¹) :=
  (path_smooth w).neg

def multiplier (x : Plane l) (w : HilbertPlane l) (t : ℝ) : ℂ :=
  Real.fourierChar (-⟪WithLp.toLp 2 x,t • w⟫_ℝ)

def frequency (x : Plane l) (w : HilbertPlane l) : ℂ :=
  -(2 * (π : ℂ) * (⟪WithLp.toLp 2 x,w⟫_ℝ : ℂ)) * Complex.I

theorem multiplier_deriv (x : Plane l) (w : HilbertPlane l) :
    HasDerivAt (multiplier x w) (frequency x w) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const ⟪WithLp.toLp 2 x,w⟫_ℝ).neg.const_mul
    (2*π)).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  · funext t
    simp [multiplier,Real.fourierChar_apply,inner_smul_right]
  · simp [frequency]
    ring

theorem multiplier_zero (x : Plane l) (w : HilbertPlane l) : multiplier x w 0 = 1 := by
  simp [multiplier]

theorem conj_pairing (u v : Model l) : Complex.conjCLE (pairing u v) = pairing v u := by
  rw [pairing_wave,pairing_wave]
  exact inner_conj_symm _ _

theorem moving_test (u g : Model l) (x : Plane l) (w : HilbertPlane l) (t : ℝ) :
    Complex.conjCLE (pairing (rho (path w t) u) (rho (displacement x) g)) =
      multiplier x w t * pairing (rho (displacement x) (rho (path w t)⁻¹ g)) u := by
  have e : rho (displacement x) g =
      multiplier x w t • rho (path w t) (rho (displacement x) (rho (path w t)⁻¹ g)) := by
    have he : rho (path w t) (rho (path w t)⁻¹ g) = g := by
      rw [← rho_mul,mul_inv_cancel,rho_one]
    exact (congrArg (rho (displacement x)) he.symm).trans
      (commute (schrodinger_category l) (t • w) x (rho (path w t)⁻¹ g))
  rw [conj_pairing,e,← rho_unitary (path w t) (rho (displacement x) (rho (path w t)⁻¹ g)) u,
    pairing_wave,pairing_wave,map_smul,inner_smul_right]

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F] {P : Point l →* (F ≃L[ℂ] F)}

theorem direction (h : InCategory P) {a : ℝ → Point l}
    (ha : ContDiff ℝ ∞ (fun t ↦ (coordinates l).symm (a t))) :
    ∃ D : F →L[ℂ] F, ∀ v, ∀ L : F →L[ℂ] ℂ,
      HasDerivAt (fun t ↦ L (P (a t) v)) (L (D v)) 0 := by
  have ht : OpenCell.Closure.Smooth (fun t ↦ (P (a t)).toContinuousLinearMap) := by
    intro v L
    have hh := (h.smooth v L).comp ha
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using hh
  obtain ⟨R,_,hr⟩ := ht.differential
  exact ⟨R 0,hr 0⟩

attribute [local instance] Kernel.schwartz_poly

/-- The tested commutator in every direction of the dual space. -/
theorem Comparison.commutator (R : Comparison P) (w : HilbertPlane l) :
    ∃ (D : F →L[ℂ] F) (E' : Model l →L[ℂ] Model l),
    ∀ g x v, Complex.conjCLE (R.coefficient g x (D v)) =
      frequency x w * Complex.conjCLE (R.coefficient g x v) +
        Complex.conjCLE (R.coefficient (E' g) x v) := by
  obtain ⟨D,hd⟩ := direction R.category (a := path w) (path_smooth w)
  obtain ⟨B,hb⟩ := direction (schrodinger_category l)
    (a := fun t ↦ (path w t)⁻¹) (inverse_smooth w)
  refine ⟨D,B,fun g x v ↦ R.dense.induction_on v ?_ (fun f ↦ ?_)⟩
  · apply isClosed_eq
    · exact Complex.conjCLE.continuous.comp ((R.coefficient g x).continuous.comp D.continuous)
    · exact (continuous_const.mul (Complex.conjCLE.continuous.comp
        (R.coefficient g x).continuous)).add
          (Complex.conjCLE.continuous.comp (R.coefficient (B g) x).continuous)
  · let L := ((innerSL ℂ (wave f)).comp
      (⟨wave,wave_cont⟩ : Model l →L[ℂ] _)).comp (rho (displacement x))
    have hL (u : Model l) : L u = pairing (rho (displacement x) u) f :=
      (pairing_wave _ _).symm
    have he (t : ℝ) :
        Complex.conjCLE (R.coefficient g x (P (path w t) (R.T f))) =
          multiplier x w t * L (rho (path w t)⁻¹ g) := by
      rw [← R.equivariant,R.coefficient_image,hL,moving_test]
    have h₁ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd (R.T f) (R.coefficient g x))
    have h₂ := (multiplier_deriv x w).mul (hb g L)
    have ht : HasDerivAt (fun t ↦ Complex.conjCLE (R.coefficient g x (P (path w t) (R.T f))))
        (Complex.conjCLE (R.coefficient g x (D (R.T f)))) 0 := h₁
    rw [funext he]
      at ht
    rw [R.coefficient_image,R.coefficient_image,conj_pairing,conj_pairing,← hL,← hL]
    apply ht.unique
    change HasDerivAt (fun t ↦ multiplier x w t * L (rho (path w t)⁻¹ g))
      (frequency x w * L (rho (path w 0)⁻¹ g) + multiplier x w 0 * L (B g)) 0 at h₂
    rw [multiplier_zero,one_mul,path_zero,inv_one,rho_one] at h₂
    exact h₂

end BMSZ.Analysis.Heisenberg.Weyl
