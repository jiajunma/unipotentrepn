import CombUnipotent.Analysis.HeisenbergDilation

/-!
# Unitarity of the two actions

The Jacobian is computed from the real diagonal matrix and the
normalizing factor is its positive square root. Pairings are
linear in the first slot, in the convention of the matrix integral.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset MeasureTheory

variable {l : ℕ}

def pairing (u v : Model l) : ℂ := ∫ x, u x * star (v x)

theorem rho_unitary (a : Point l) (u v : Model l) :
    pairing (rho a u) (rho a v) = pairing u v := by
  have he (x : Coord l) :
      rho a u x * star (rho a v x) = u (x+√2 • a.q) * star (v (x+√2 • a.q)) := by
    rw [rho_apply,rho_apply,star_mul,mul_comm (star (v _)),mul_mul_mul_comm,chi_star,one_mul]
  unfold pairing
  simp_rw [he]
  exact integral_add_right_eq_self (fun x ↦ u x * star (v x)) (√2 • a.q)

theorem dilate_volume (w : Coord l) :
    Measure.map (dilate w) volume = ENNReal.ofReal (exp (∑ i, w i)) • volume := by
  let M := Matrix.diagonal (fun i ↦ exp (-w i))
  have hm : dilate w = M.mulVecLin := by
    ext x i
    simp only [dilate,M,Matrix.mulVecLin_diagonal,LinearMap.pi_apply,
      LinearMap.smul_apply,LinearMap.coe_proj,smul_eq_mul]
  have hd : M.det = exp (-(∑ i, w i)) := by
    rw [show M = Matrix.diagonal _ from rfl,Matrix.det_diagonal,← exp_sum,sum_neg_distrib]
  rw [hm,Real.map_matrix_volume_pi_eq_smul_volume_pi (hd.trans_ne (exp_ne_zero _)),
    hd,exp_neg,inv_inv,abs_of_pos (exp_pos _)]

theorem integral_dilate (w : Coord l) (f : Coord l → ℂ) :
    (∫ x, f (dilate w x)) = (exp (∑ i, w i) : ℂ) * ∫ x, f x := by
  have h := integral_map_equiv (μ := (volume : Measure (Coord l)))
    (coordEquiv w).toHomeomorph.toMeasurableEquiv f
  change (∫ x, f x ∂(Measure.map (dilate w) volume)) = (∫ x, f (dilate w x)) at h
  rw [← h,dilate_volume,integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,
    Complex.real_smul]

theorem factor_sq (w : Coord l) :
    factor w * star (factor w) * (exp (∑ i, w i) : ℂ) = 1 := by
  rw [factor,← starRingEnd_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← exp_add,← exp_add]
  ring_nf
  simp

theorem scale_unitary (w : Coord l) (u v : Model l) :
    pairing (scale w u) (scale w v) = pairing u v := by
  have he (x : Coord l) : scale w u x * star (scale w v x) =
      factor w * star (factor w) * (u (dilate w x) * star (v (dilate w x))) := by
    rw [scale_apply,scale_apply,star_mul]
    ring
  unfold pairing
  simp_rw [he]
  rw [integral_const_mul,integral_dilate w (fun x ↦ u x * star (v x)),
    ← mul_assoc,factor_sq,one_mul]

theorem scale_coefficient (w : Coord l) (ζ : ℂ) (u v : Model l) :
    pairing (ζ • scale w u) v = ∫ x, schrodinger w ζ u v x := by
  simp only [pairing,schrodinger_eq]

theorem vacuum_coefficient (w : Coord l) (ζ : ℂ) :
    pairing (ζ • scale w (Vacuum.vector l)) (Vacuum.vector l) =
      ζ * ((∏ i, RankOne.overlap (w i) : ℝ) : ℂ) := by
  rw [scale_coefficient,Vacuum.gaussian_integral]

theorem inner_eq (u v : Model l) :
    inner ℂ (u.toLp 2 volume) (v.toLp 2 volume) = pairing v u := by
  rw [SchwartzMap.inner_toL2_toL2_eq u v volume]
  rfl

theorem unit (l : ℕ) : pairing (Vacuum.vector l) (Vacuum.vector l) = 1 :=
  Vacuum.unit_vector l

end BMSZ.Analysis.Heisenberg
