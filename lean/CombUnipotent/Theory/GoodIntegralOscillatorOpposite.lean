import CombUnipotent.Theory.GoodIntegralOscillatorSmaller
import CombUnipotent.Analysis.IntegralFockReflectionPhase

/-! # An opposite signature reverses the form and the grading simultaneously -/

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

structure Change (S T : ClassicalGroup) where
  e : S.V ≃ₗ[ℂ] T.V
  real : ∀ x, e (S.space.J x) = T.space.J (e x)
  grade : ∀ x, e (S.space.L x) = -T.space.L (e x)
  form : ∀ x y, T.space.B (e x) (e y) = -S.space.B x y

namespace Change

theorem exists_of_signatures (hs : S.sig.kind = T.sig.kind)
    (he : (S.sig.p,S.sig.q) = (T.sig.q,T.sig.p)) : Nonempty (Change S T) := by
  have ha : S.space.gradingSignature = T.space.opposite.gradingSignature := by
    rw [T.space.gradingSignature_swap T.space.opposite T.space.opposite_S,
      S.native.matched.signature,T.native.matched.signature]
    exact he
  have hb : S.space.ε = T.space.ε := by
    rw [S.native.matched.eps,T.native.matched.eps,Polar.Lie.sign,Polar.Lie.sign,
      Polar.Lie.diagonal,Polar.Lie.diagonal,hs]
  have hd : S.space.d = T.space.d := by
    rw [S.native.matched.d,T.native.matched.d,Polar.Lie.grading,Polar.Lie.grading,hs]
  obtain ⟨e,hj,hl,h⟩ := Classification.classify S.space T.space.opposite ha hb hd
  refine ⟨e,hj,hl,fun x y ↦ ?_⟩
  exact neg_eq_iff_eq_neg.mp (h x y)

variable (D : Change S T)

def symm : Change T S where
  e := D.e.symm
  real x := by apply D.e.injective; rw [D.real,D.e.apply_symm_apply,D.e.apply_symm_apply]
  grade x := by
    apply D.e.injective
    rw [D.e.apply_symm_apply,map_neg,D.grade,D.e.apply_symm_apply,neg_neg]
  form x y := by rw [← neg_eq_iff_eq_neg,← D.form,D.e.apply_symm_apply,D.e.apply_symm_apply]

def conjugate : S.space.realGroup →* T.space.realGroup where
  toFun g := ⟨D.e.symm.trans (g.val.trans D.e),by
    constructor
    · intro x y
      exact (D.form _ _).trans ((congrArg Neg.neg ((g.property.1 _ _).trans
        (D.symm.form x y))).trans (neg_neg _))
    intro x
    change T.space.J (D.e (g.val (D.e.symm x))) = D.e (g.val (D.symm.e (T.space.J x)))
    rw [← D.real,g.property.2,D.symm.real]
    rfl⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ D.e.apply_symm_apply x)
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change D.e (g.val (h.val _)) = D.e (g.val (D.e.symm (D.e (h.val _))))
    rw [D.e.symm_apply_apply]

theorem compatible (g : S.space.realGroup) (x : S.V) :
    (D.conjugate g).val (D.e x) = D.e (g.val x) := by
  change D.e (g.val (D.e.symm (D.e x))) = _
  rw [D.e.symm_apply_apply]

theorem onto : Function.Surjective D.conjugate := by
  refine fun g ↦ ⟨D.symm.conjugate g,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change D.e (D.e.symm (g.val (D.e (D.e.symm x)))) = _
  rw [D.e.apply_symm_apply,D.e.apply_symm_apply]

end Change
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
