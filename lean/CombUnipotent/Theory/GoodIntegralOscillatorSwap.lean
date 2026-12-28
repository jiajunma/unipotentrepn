import CombUnipotent.Theory.GoodIntegralOscillatorOpposite

/-! # Transport between the two quaternionic real groups of opposite signature -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Change

variable (D : Change S T)

def project : S.G →* T.H :=
  T.matrix.rep.symm.toMonoidHom.comp (D.conjugate.comp S.native.defining.data.rep)

theorem project_eq (g : S.G) :
    T.matrix.rep (D.project g) = D.conjugate (S.native.defining.data.rep g) :=
  T.matrix.rep.apply_symm_apply _

theorem project_continuous : Continuous D.project := by
  let b := S.space.polarBasis
  let d := T.space.polarBasis
  let P := LinearMap.toMatrix b d D.e.toLinearMap
  let Q := LinearMap.toMatrix d b D.e.symm.toLinearMap
  have he (g) : T.matrix.matrix (D.project g) =
      P * S.matrix.matrix (S.native.cover.proj g) * Q := by
    unfold ClassicalSpace.MatrixModel.matrix
    rw [D.project_eq]
    change LinearMap.toMatrix d d ((D.e.toLinearMap.comp
      (S.matrix.rep (S.native.cover.proj g)).val.toLinearMap).comp D.e.symm.toLinearMap) = _
    rw [LinearMap.toMatrix_comp d b d,LinearMap.toMatrix_comp b b d]
  apply T.native.native.continuous_iff.mpr
  have hm := S.native.native.continuous.comp S.native.cover.cont
  exact ((continuous_const.matrix_mul hm).matrix_mul continuous_const).congr fun g ↦ (he g).symm

theorem project_compact (k : S.native.K) : D.project k.val ∈ T.matrix.compact := by
  rw [T.matrix.mem_compact,D.project_eq]
  refine ⟨(D.conjugate _).property,?_⟩
  intro x
  let g := S.matrix.rep (S.native.cover.proj k.val)
  change T.space.L (D.e (g.val (D.symm.e x))) = D.e (g.val (D.symm.e (T.space.L x)))
  have h (z) : S.space.L (g.val z) = g.val (S.space.L z) := k.property.2 z
  rw [D.symm.grade,map_neg,map_neg,← h,D.grade,neg_neg]

structure Lift (D : Change S T) where
  elem : S.G →* T.G
  cont : Continuous elem
  onto : Function.Surjective elem
  compact : ∀ g ∈ S.native.K, elem g ∈ T.native.K
  intertwines : ∀ g x, (T.native.defining.data.rep (elem g)).val (D.e x) =
    D.e ((S.native.defining.data.rep g).val x)

theorem lift (t : T.CoverData) (h : T.sig.kind = .Cstar) : Nonempty (Lift D) := by
  let e := MulEquiv.ofBijective T.native.cover.proj
    ⟨t.linear (by rw [h]; decide),T.native.cover.onto⟩
  have hc : Continuous e.symm :=
    (T.native.cover.openMap.isQuotientMap T.native.cover.cont
      T.native.cover.onto).continuous_iff.mpr (continuous_id.congr
        fun x ↦ (e.symm_apply_apply x).symm)
  let φ := e.symm.toMonoidHom.comp D.project
  have hm (g) : T.native.cover.proj (φ g) = D.project g := e.apply_symm_apply _
  refine ⟨φ,hc.comp D.project_continuous,?_,?_,?_⟩
  · exact e.symm.surjective.comp (T.matrix.rep.symm.surjective.comp (D.onto.comp S.onto))
  · intro g hg
    change T.native.cover.proj (φ g) ∈ T.matrix.compact
    rw [hm]
    exact D.project_compact ⟨g,hg⟩
  intro g x
  change (T.matrix.rep (T.native.cover.proj (φ g))).val (D.e x) = _
  rw [hm,D.project_eq]
  exact D.compatible _ _

end Change
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
