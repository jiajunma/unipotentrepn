import CombUnipotent.Analysis.HeisenbergSiegel
import CombUnipotent.Analysis.HeisenbergCotangent

/-! # The half-density correction for a general linear change -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}


namespace HalfDensity

variable (A : Coord l ≃L[ℝ] Coord l)

def jac : ℝ := A.symm.toContinuousLinearMap.det

theorem jac_ne : jac A ≠ 0 := by
  change LinearMap.det A.symm.toLinearEquiv.toLinearMap ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

def scalar : ℂ := ↑(√|jac A|)

theorem scalar_ne : scalar A ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (jac_ne A))).ne'

def op : Model l ≃L[ℂ] Model l :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (scalar A • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm)
    ((scalar A)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A)
    (by
      ext1 u
      ext x
      change scalar A * ((scalar A)⁻¹ * u (A (A.symm x))) = u x
      rw [ContinuousLinearEquiv.apply_symm_apply,mul_inv_cancel_left₀ (scalar_ne A)])
    (by
      ext1 u
      ext x
      change (scalar A)⁻¹ * (scalar A * u (A.symm (A x))) = u x
      rw [ContinuousLinearEquiv.symm_apply_apply,inv_mul_cancel_left₀ (scalar_ne A)])

theorem op_apply (u : Model l) (x : Coord l) : op A u x = scalar A * u (A.symm x) := rfl

theorem integral (f : Coord l → ℂ) :
    (∫ x, f (A.symm x)) = (↑|(jac A)⁻¹| : ℂ) * ∫ x, f x := by
  have hm : Measure.map A.symm volume = ENNReal.ofReal |(jac A)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := A.symm.toLinearEquiv.toLinearMap) (jac_ne A)
  have he := integral_map_equiv (μ := (volume : Measure (Coord l)))
    A.symm.toHomeomorph.toMeasurableEquiv f
  change (∫ x, f x ∂(Measure.map A.symm volume)) = (∫ x, f (A.symm x)) at he
  rw [← he,hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),Complex.real_smul]

theorem scalar_sq : scalar A * star (scalar A) * (↑|(jac A)⁻¹| : ℂ) = 1 := by
  rw [scalar,← starRingEnd_apply,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,
    Real.sq_sqrt (abs_nonneg _),← Complex.ofReal_mul,abs_inv,mul_inv_cancel₀
      (abs_ne_zero.mpr (jac_ne A)),Complex.ofReal_one]

theorem iso (u v : Model l) : pairing (op A u) (op A v) = pairing u v := by
  have he (x : Coord l) :
      op A u x * star (op A v x) =
        scalar A * star (scalar A) * (u (A.symm x) * star (v (A.symm x))) := by
    rw [op_apply,op_apply,star_mul]
    ring
  unfold pairing
  simp_rw [he]
  rw [integral_const_mul,integral A (fun x ↦ u x * star (v x)),← mul_assoc,scalar_sq,one_mul]

theorem cov (a : Point l) (u : Model l) (p : Coord l)
    (hp : ∀ q, dot p (A q) = dot a.p q) :
    op A (rho a u) = rho ⟨A a.q,p,a.z⟩ (op A u) := by
  ext x
  obtain ⟨y,rfl⟩ := A.surjective x
  rw [op_apply,rho_apply,rho_apply,op_apply]
  simp only [phase,hp,map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  rw [mul_left_comm]

end HalfDensity

end BMSZ.Analysis.Heisenberg
