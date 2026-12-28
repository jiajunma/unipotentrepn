import CombUnipotent.Theory.ActualIntegralTransport

/-! # Transport of the full and integral quotients on the same representatives -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

namespace IntegralChange
variable {t t' : Theta S X x} {p : Paint (x :: xs)}

variable {i : Model t.l ≃L[ℂ] Model t'.l}

def Matches (t t' : Theta S X x) (i : Model t.l ≃L[ℂ] Model t'.l) : Prop :=
  ∃ f : t.space ≃L[ℂ] t'.space,
    (∀ z, f ((differences t.Ω t.input).mkQ z) =
      (differences t'.Ω t'.input).mkQ (onTensor t t' i z)) ∧
    ∀ g x, f (t.output g x) = t'.output g (f x)

theorem lift_change (hi : Intertwines t t' i) (h : t.Characters p) (h' : t'.Characters p) :
    Matches t t' i := by
  obtain ⟨ha,hb⟩ := same_characters h h'
  obtain ⟨e,he⟩ := full_congr (a := fun g ↦
    CompletedTensor.map (t'.input g) (Analysis.Symplectic.source t'.Ω g)) (b := fun g ↦
    CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g))
    (onTensor t t' i) (source_tensor hi ha)
  have hof (z) : e.symm ((differences t.Ω t.input).mkQ z) =
      (differences t'.Ω t'.input).mkQ (onTensor t t' i z) :=
    e.symm_apply_eq.mpr (he z).symm
  refine ⟨e.symm,hof,fun g x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (differences t.Ω t.input).mkQ_surjective x
  erw [hof z]
  change e.symm (t.after.val g • (differences t.Ω t.input).mkQ
      ((Analysis.Symplectic.target t.Ω).onTensor X.E g z)) =
    t'.after.val g • (differences t'.Ω t'.input).mkQ
      ((Analysis.Symplectic.target t'.Ω).onTensor X.E g (onTensor t t' i z))
  erw [map_smul,hb,hof,target_tensor hi]
  rfl

variable {v w : Witness X} {I : t.Integral v} {J : t'.Integral w}

/-- The integral quotient presentations are compared after applying the
two character factors of (3.16). -/
def IntegralMatches (i : Model t.l ≃L[ℂ] Model t'.l)
    (I : t.Integral v) (J : t'.Integral w) : Prop :=
  ∃ f : (CompletedTensor X.E (Model t.l) ⧸ I.matrix.form.ker) ≃L[ℂ]
        (CompletedTensor X.E (Model t'.l) ⧸ J.matrix.form.ker),
    (∀ z, f (I.matrix.form.ker.mkQ z) = J.matrix.form.ker.mkQ (onTensor t t' i z)) ∧
    ∀ g x, f (t.quotient v I g x) = t'.quotient w J g (f x)

theorem Matches.integral (h : Matches t t' i) (hI : t.Identifies I) (hJ : t'.Identifies J) :
    IntegralMatches i I J := by
  obtain ⟨f,hf,af⟩ := h
  obtain ⟨a,ha,aa⟩ := hI
  obtain ⟨b,hb,ab⟩ := hJ
  refine ⟨(a.symm.trans f).trans b,fun z ↦ ?_,fun g x ↦ ?_⟩
  · rw [← ha,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
      a.symm_apply_apply,hf,hb]
  obtain ⟨y,rfl⟩ := a.surjective x
  change b (f (a.symm (t.quotient v I g (a y)))) = t'.quotient w J g (b (f (a.symm (a y))))
  erw [← aa,a.symm_apply_apply,a.symm_apply_apply,af,ab]

end IntegralChange

end BMSZ.Theory
