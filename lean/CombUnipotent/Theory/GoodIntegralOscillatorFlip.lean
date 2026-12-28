import CombUnipotent.Theory.GoodIntegralOscillatorMirror

/-! # The anti-symplectic phase map in arbitrary adapted coordinates -/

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

namespace Anti
open SignedIsometry

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} (A : Anti C D)
  (F : Adapted C l) (J : Adapted D l)

def phase : Module.End ℝ (Phase l) :=
  realPart.comp <| ((J.e.symm.toLinearMap.comp
    (A.e.toLinearMap.comp F.e.toLinearMap)).restrictScalars ℝ).comp inc

theorem phase_vec (x : Phase l) : J.vec (A.phase F J x) = A.e (F.vec x) :=
  J.recover (v := A.e (F.vec x)) (by rw [← A.real,F.fixed])

theorem norm (x : Phase l) : ‖A.phase F J x‖ = ‖x‖ := by
  have hv (v : V) : D.h (A.e v) (A.e v) = C.h v v := by
    have h : D.L (A.e v) = -A.e (C.L v) := by rw [A.grade,neg_neg]
    rw [ClassicalSpace.h,ClassicalSpace.h,← A.real,h,
      LinearMap.BilinForm.neg_left,A.form,neg_neg]
  have h := J.inner (A.phase F J x) (A.phase F J x)
  rw [A.phase_vec,hv,← F.inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem phase_turn (x : Phase l) : A.phase F J (turn l x) = -turn l (A.phase F J x) := by
  apply J.injective
  rw [A.phase_vec,F.vec_turn,map_neg,A.grade,J.vec_neg,J.vec_turn,A.phase_vec]

theorem operator :
    ∃ M : Implementer l, M.op (Vacuum.vector l) = Vacuum.vector l ∧ M.UnitaryFrame ∧ ∀ x z,
      Implementer.flipP l (M.sym (point x z)) = point (A.phase F J x) (-z) := by
  let a := LinearMap.toContinuousLinearMap ((SignedIsometry.flip l).comp (A.phase F J))
  have ha : good a := by
    intro x
    change ‖SignedIsometry.flip l (A.phase F J x)‖ = _ ∧
      SignedIsometry.flip l (A.phase F J (turn l x)) = turn l (SignedIsometry.flip l _)
    rw [flip_norm,A.norm,A.phase_turn,map_neg,flip_turn,neg_neg]
    exact ⟨rfl,rfl⟩
  let g := ContinuousLinearMap.isUnit_iff_bijective.mpr (good_bijective a ha)
  let k : K l := ⟨g.unit,ha⟩
  refine ⟨(oscillator l).atPoint k,action_fixed k,(rotations l).unitary k,?_⟩
  intro x z
  rw [oscillator_point]
  change Implementer.flipP l (point (SignedIsometry.flip l (A.phase F J x)) z) = _
  apply Point.ext
  · rfl
  · change -(-(point (A.phase F J x) (-z)).p) = _
    rw [neg_neg]
  rfl

theorem action {g : C.realGroup} {a : D.realGroup}
    (h : ∀ v, A.e (g.val v) = a.val (A.e v)) (x : Phase l) :
    A.phase F J (F.act g x) = J.act a (A.phase F J x) := by
  apply J.injective
  rw [A.phase_vec,F.act_vec,J.act_vec,A.phase_vec,h]

end Anti
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
