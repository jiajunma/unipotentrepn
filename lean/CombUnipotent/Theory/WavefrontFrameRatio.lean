import CombUnipotent.Theory.WavefrontFrameQuotient

/-! # The induction frame at an arbitrary point of the compact quotient chart -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)

theorem TangentRegular.frame_det (a : FlagVelocity C P)
    (d : Basis ι ℝ (realRadical C P)) (v : κ → orbitTangent hp.adapted.space N) :
    |(frameMatrix (h.frame a d v)).det| =
      |(frameMatrix v).det| * |(velocityMatrix a d).det| ^ 2 := by
  apply det_paired
  · exact fun i j ↦ kirillov_skew _ _
  · exact fun i j ↦ h.vertical_vertical (d i) (d j)
  · exact fun i j ↦ h.middle_vertical (v i) (d j)
  · exact fun i j ↦ h.frame_phase a d v i j
  · exact fun i j ↦ h.middle_middle (v i) (v j)

include hU in
theorem TangentRegular.frame_ratio (a : FlagVelocity C P)
    (d : OrthonormalBasis ι ℝ (realRadical C P)) (v : κ → orbitTangent hp.adapted.space N) :
    frameDensity (h.frame a d.toBasis v) =
      frameDensity v * |LinearMap.det U.toLinearEquiv.toLinearMap| * a.jacobian := by
  rw [frameDensity,frameDensity,h.frame_det,Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (abs_nonneg _),velocityMatrix_det,frequency_determinant U hU,
    h.half_dimension,pow_add]
  have hn : (2 * Real.pi) ^ radicalDimension C P ≠ 0 := by positivity
  rw [show ∀ x y z t : ℝ, x * (y * z * t) = x * z * t * y by intros;ring,
    mul_div_mul_right _ _ hn,div_mul_eq_mul_div,div_mul_eq_mul_div]

include hU in
theorem TangentRegular.frame_paired (a : FlagVelocity C P)
    (d : OrthonormalBasis ι ℝ (realRadical C P)) (v : κ → orbitTangent hp.adapted.space N)
    (k : C.compactGroup) (c : ℝ≥0) [NeZero c] :
    frameDensity (fun i ↦ orbitTransport k X (h.frame a d.toBasis v i)) =
      frameDensity v * ((c : ℝ) * a.jacobian) *
        ((pairedHaar (E := ↥(realRadical C P)) U c).addHaarScalarFactor (radicalLebesgue C P) : ℝ) := by
  rw [frameDensity_transport,h.frame_ratio U hU,frequency_scalar _ U]
  have he := congrArg Inv.inv (pairedHaar_calibration (E := ↥(realRadical C P)) U c)
  rw [inv_inv] at he
  rw [he,NNReal.coe_mul,NNReal.coe_inv,show (frequencyJacobian (E := ↥(realRadical C P)) U : ℝ) =
    |LinearMap.det U.toLinearEquiv.toLinearMap| from rfl]
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
  field_simp

end BMSZ.Theory.WavefrontRow.Incidence.Germs
