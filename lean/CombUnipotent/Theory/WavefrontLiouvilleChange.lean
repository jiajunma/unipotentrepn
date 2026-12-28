import CombUnipotent.Theory.WavefrontLiouvilleDensity

/-! # Positivity and basis change for the normalized Liouville density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)
  {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem liouville_pos (hx : RealElement C X) (b : Basis ι ℝ (orbitTangent C X)) :
    0 < liouville C X b := by
  have hn := (BilinForm.nondegenerate_iff_det_ne_zero b).mp (kirillov_nondegenerate hx)
  exact div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hn)) (by positivity)

theorem liouville_basis (C : ClassicalSpace V) (X : Module.End ℂ V)
    (b d : Basis ι ℝ (orbitTangent C X)) :
    liouville C X d = liouville C X b * |(b.toMatrix d).det| := by
  rw [liouville,liouville,← BilinForm.toMatrix_mul_basis_toMatrix b d,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,abs_mul,abs_mul,
    show ∀ x y : ℝ, x * y * x = y * x ^ 2 by intros;ring,
    Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq (abs_nonneg _),div_mul_eq_mul_div]

theorem liouville_reindex (C : ClassicalSpace V) (X : Module.End ℂ V)
    (b : Basis ι ℝ (orbitTangent C X)) [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    liouville C X (b.reindex e) = liouville C X b := by
  have he : LinearMap.BilinForm.toMatrix (b.reindex e) (kirillov C X) =
      Matrix.submatrix (LinearMap.BilinForm.toMatrix b (kirillov C X)) e.symm e.symm := by
    ext i j
    rw [BilinForm.toMatrix_apply,Matrix.submatrix_apply,BilinForm.toMatrix_apply]
    simp only [Basis.reindex_apply]
  rw [liouville,liouville,he,Matrix.det_submatrix_equiv_self]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
