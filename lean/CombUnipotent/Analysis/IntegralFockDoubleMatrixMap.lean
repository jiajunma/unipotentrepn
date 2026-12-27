import CombUnipotent.Analysis.IntegralFockDoublePair

/-! # Transporting an arbitrary defining model to another with the same signature -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots

structure MatrixChange (A U : ClassicalGroup) where
  sig : A.sig = U.sig
  e : A.V ≃ₗ[ℂ] U.V
  real : ∀ x, e (A.space.J x) = U.space.J (e x)
  grade : ∀ x, e (A.space.L x) = U.space.L (e x)
  form : ∀ x y, U.space.B (e x) (e y) = A.space.B x y

namespace MatrixChange

variable {A U : ClassicalGroup} (D : MatrixChange A U)

theorem nonempty (h : A.sig = U.sig) : Nonempty (MatrixChange A U) := by
  have hs : A.space.gradingSignature = U.space.gradingSignature := by
    rw [A.native.matched.signature,U.native.matched.signature,h]
  have he : A.space.ε = U.space.ε := by rw [A.native.matched.eps,U.native.matched.eps,h]
  have hd : A.space.d = U.space.d := by rw [A.native.matched.d,U.native.matched.d,h]
  obtain ⟨e,hJ,hL,hB⟩ := Classification.classify A.space U.space hs he hd
  exact ⟨⟨h,e,hJ,hL,hB⟩⟩

def symm : MatrixChange U A where
  sig := D.sig.symm
  e := D.e.symm
  real x := by apply D.e.injective; rw [D.real,D.e.apply_symm_apply,D.e.apply_symm_apply]
  grade x := by apply D.e.injective; rw [D.grade,D.e.apply_symm_apply,D.e.apply_symm_apply]
  form x y := by rw [← D.form,D.e.apply_symm_apply,D.e.apply_symm_apply]

def conjugate : A.space.realGroup →* U.space.realGroup where
  toFun g := ⟨D.e.symm.trans (g.val.trans D.e),by
    constructor
    · intro x y
      exact (D.form _ _).trans ((g.property.1 _ _).trans (D.symm.form x y))
    intro x
    change U.space.J (D.e (g.val (D.e.symm x))) = D.e (g.val (D.symm.e (U.space.J x)))
    rw [← D.real,g.property.2,D.symm.real]
    rfl⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ D.e.apply_symm_apply x)
  map_mul' g b := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change D.e (g.val (b.val _)) = D.e (g.val (D.e.symm (D.e (b.val _))))
    rw [D.e.symm_apply_apply]

theorem conjugate_apply (g : A.space.realGroup) (y : U.V) :
    (D.conjugate g).val y = D.e (g.val (D.e.symm y)) := rfl

theorem conjugate_back (g : A.space.realGroup) :
    D.symm.conjugate (D.conjugate g) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change D.e.symm (D.e (g.val (D.e.symm (D.e x)))) = _
  rw [D.e.symm_apply_apply,D.e.symm_apply_apply]

def project : A.G →* U.H :=
  U.matrix.rep.symm.toMonoidHom.comp (D.conjugate.comp A.native.defining.data.rep)

theorem project_eq (g : A.G) :
    U.matrix.rep (D.project g) = D.conjugate (A.native.defining.data.rep g) :=
  U.matrix.rep.apply_symm_apply _

theorem project_continuous : Continuous D.project := by
  let b := A.space.polarBasis
  let d := U.space.polarBasis
  let P := LinearMap.toMatrix b d D.e.toLinearMap
  let Q := LinearMap.toMatrix d b D.e.symm.toLinearMap
  have he (g) : U.matrix.matrix (D.project g) = P * A.matrix.matrix (A.native.cover.proj g) * Q := by
    unfold ClassicalSpace.MatrixModel.matrix
    rw [D.project_eq]
    change LinearMap.toMatrix d d ((D.e.toLinearMap.comp
      (A.matrix.rep (A.native.cover.proj g)).val.toLinearMap).comp D.e.symm.toLinearMap) = _
    rw [LinearMap.toMatrix_comp d b d,LinearMap.toMatrix_comp b b d]
  apply U.native.native.continuous_iff.mpr
  have hm := A.native.native.continuous.comp A.native.cover.cont
  exact ((continuous_const.matrix_mul hm).matrix_mul continuous_const).congr fun g ↦ (he g).symm

theorem project_compact (k : A.native.K) : D.project k.val ∈ U.matrix.compact := by
  rw [U.matrix.mem_compact,D.project_eq]
  refine ⟨(D.conjugate _).property,?_⟩
  intro x
  let g := A.matrix.rep (A.native.cover.proj k.val)
  change U.space.L (D.e (g.val (D.symm.e x))) = D.e (g.val (D.symm.e (U.space.L x)))
  rw [← D.grade,D.symm.grade]
  have h (z) : A.space.L (g.val z) = g.val (A.space.L z) := k.property.2 z
  rw [h]

end MatrixChange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
