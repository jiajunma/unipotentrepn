import CombUnipotent.Homogeneous.SectionSpan

/-! # Extracting a square basis from a spanning family -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {ι L : Type*} [Field L]

/-- Choose a basis inside the given set, with the original index type.
This also works for a zero-dimensional fibre. -/
theorem extract_basis [Finite ι] (S : Set (ι → L)) (h : Submodule.span L S = ⊤) :
    ∃ e : Module.Basis ι L (ι → L), ∀ i, e i ∈ S := by
  obtain ⟨T,hT,he,hi⟩ := exists_linearIndependent L S
  have ht : ⊤ ≤ Submodule.span L (Set.range (Subtype.val : T → ι → L)) := by
    rw [Subtype.range_coe,he,h]
  let f := Module.Basis.mk hi ht
  let e := f.indexEquiv (Pi.basisFun L ι)
  refine ⟨f.reindex e,fun i ↦ ?_⟩
  rw [Module.Basis.coe_reindex,Function.comp_apply]
  simpa only [f,Module.Basis.mk_apply] using hT (e.symm i).property

/-- An evaluation matrix whose columns form a basis has nonzero determinant. -/
theorem det_of_basis [Fintype ι] [DecidableEq ι] (U : Matrix ι ι L)
    (f : Module.Basis ι L (ι → L)) (h : ∀ j, U.col j = f j) : U.det ≠ 0 := by
  let a := Pi.basisFun L ι
  let e := a.equiv f (Equiv.refl ι)
  have he : U.mulVecLin = e.toLinearMap := by
    apply a.ext
    intro i
    change U.mulVec (a i) = a.equiv f (Equiv.refl ι) (a i)
    rw [Module.Basis.equiv_apply]
    unfold a
    rw [Pi.basisFun_apply,Matrix.mulVec_single_one]
    exact h i
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective U.mulVecLin
  rw [he]
  exact e.injective

end BMSZ.Homogeneous
