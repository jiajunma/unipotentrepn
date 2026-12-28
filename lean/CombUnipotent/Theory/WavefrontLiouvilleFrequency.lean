import CombUnipotent.Theory.WavefrontLiouvilleBasis

/-! # The transverse determinant in the chosen Fourier convention -/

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

include hU

theorem frequency_matrix (d : OrthonormalBasis ι ℝ (realRadical C P)) :
    LinearMap.BilinForm.toMatrix d.toBasis (radicalPhase C P) =
      (2 * Real.pi) • LinearMap.toMatrix d.toBasis d.toBasis U.toLinearEquiv.toLinearMap := by
  ext i j
  rw [BilinForm.toMatrix_apply,Matrix.smul_apply,LinearMap.toMatrix_apply,← hU]
  change 2 * Real.pi * inner ℝ (d i) (U (d j)) = 2 * Real.pi * d.repr (U (d j)) i
  rw [OrthonormalBasis.repr_apply_apply]

theorem frequency_determinant (d : OrthonormalBasis ι ℝ (realRadical C P)) :
    |(LinearMap.BilinForm.toMatrix d.toBasis (radicalPhase C P)).det| =
      (2 * Real.pi) ^ radicalDimension C P * |LinearMap.det U.toLinearEquiv.toLinearMap| := by
  rw [frequency_matrix U hU,Matrix.det_smul,LinearMap.det_toMatrix,abs_mul,abs_pow,
    abs_of_pos (show 0 < 2 * Real.pi by positivity),radicalDimension,finrank_eq_card_basis d.toBasis]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
