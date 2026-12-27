import CombUnipotent.Analysis.IntegralFockBlockMatrix

/-! # Continuity and compact determinant of the diagonal embedding -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} (d : OrthogonalSum R.space A.space U.space)

theorem continuous : Continuous (matrix d) := by
  let b := R.space.polarBasis
  let c := A.space.polarBasis
  let e := U.space.polarBasis
  let p := (LinearMap.fst ℂ A.V U.V).comp d.e.toLinearMap
  let q := (LinearMap.snd ℂ A.V U.V).comp d.e.toLinearMap
  let x := d.e.symm.toLinearMap.comp (LinearMap.inl ℂ A.V U.V)
  let y := d.e.symm.toLinearMap.comp (LinearMap.inr ℂ A.V U.V)
  have he (g : A.G × U.G) :
      R.matrix.matrix (matrix d g) = LinearMap.toMatrix c b x *
        A.matrix.matrix (A.native.cover.proj g.1) * LinearMap.toMatrix b c p +
        LinearMap.toMatrix e b y * U.matrix.matrix (U.native.cover.proj g.2) *
          LinearMap.toMatrix b e q := by
    have h : (R.matrix.rep (matrix d g)).val.toLinearMap =
        (x.comp (A.matrix.rep (A.native.cover.proj g.1)).val.toLinearMap).comp p +
        (y.comp (U.matrix.rep (U.native.cover.proj g.2)).val.toLinearMap).comp q := by
      apply LinearMap.ext
      intro v
      apply d.e.injective
      change d.e ((R.matrix.rep (matrix d g)).val v) = d.e (d.e.symm
        ((A.native.defining.data.rep g.1).val (d.e v).1,0) + d.e.symm
        (0,(U.native.defining.data.rep g.2).val (d.e v).2))
      rw [map_add,d.e.apply_symm_apply,d.e.apply_symm_apply,matrix_eq d g.1 g.2]
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    unfold ClassicalSpace.MatrixModel.matrix
    rw [h,map_add,LinearMap.toMatrix_comp b c b,LinearMap.toMatrix_comp c c b,
      LinearMap.toMatrix_comp b e b,LinearMap.toMatrix_comp e e b]
  apply R.native.native.continuous_iff.mpr
  have hg := A.native.native.continuous.comp A.native.cover.cont
  have hu := U.native.native.continuous.comp U.native.cover.cont
  exact (((continuous_const.matrix_mul (hg.comp continuous_fst)).matrix_mul continuous_const).add
    ((continuous_const.matrix_mul (hu.comp continuous_snd)).matrix_mul continuous_const)).congr
    fun g ↦ (he g).symm

theorem det (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)
    (ha : A.sig.kind = .M) (hu : U.sig.kind = .M) (hr : R.sig.kind = .M)
    (g : A.native.K) (y : U.G) (v : R.G) (h : R.native.cover.proj v = matrix d (g.val,y)) :
    gradeDet R.native.defining v =
      (gradeDet A.native.defining g.val)⁻¹ * gradeDet U.native.defining y := by
  have h₁ := a.standard.line.phase (Or.inr (Or.inl ha))
  have h₂ := u.standard.line.phase (Or.inr (Or.inl hu))
  have h₃ := r.standard.line.phase (Or.inr (Or.inl hr))
  have hdiag : d.Diagonal (R.native.defining.data.rep v)
      (A.native.defining.data.rep g) (U.native.defining.data.rep y) := by
    change d.Diagonal (R.matrix.rep (R.native.cover.proj v)) _ _
    rw [h]
    exact matrix_eq d _ _
  exact (block_det d (h₃.trans h₁.symm) (h₃.trans h₂.symm) hdiag).trans
    (congrArg (· * gradeDet U.native.defining y) (opposite_det A.space h₁ _ g.prop))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
