import CombUnipotent.Theory.GoodIntegralIsometryTensor

/-! # Normalizing a change of oscillator realization on the theta quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open IntegralChange

variable {S A : Stage} {n : ℕ} {X : Smooth A} {t q : Theta S X n}
  {i : Model t.l ≃L[ℂ] Model q.l}

structure Isometric (t q : Theta S X n) (v : Witness t.rep) (w : Witness q.rep) where
  i : Model t.l ≃L[ℂ] Model q.l
  equivariant : Intertwines t q i
  f : t.rep.E ≃L[ℂ] q.rep.E
  vectors : ∀ x, f (project t x) = project q (onTensor t q i x)
  action : ∀ g x, f (t.rep.π g x) = q.rep.π g (f x)
  inner : ∀ x y, metric w (f x) (f y) = metric v x y

theorem normalize (v : Witness t.rep) (w : Witness q.rep)
    (hu : UniqueMetric t.rep) (hn : Nontrivial t.rep.E) (hi : Intertwines t q i)
    (hm : Matches t q i) : Nonempty (Isometric t q v w) := by
  obtain ⟨f,hf,ha⟩ := hm
  let g : t.rep.E ≃L[ℂ] q.rep.E := f
  obtain ⟨c,hc,hg,he⟩ := isometry (X := t.rep) (Y := q.rep) g ha v w hu hn
  refine ⟨rescale c hc i,rescale_intertwines hi c hc,rescale c hc g,?_,hg,he⟩
  intro x
  rw [rescale_apply,rescale_tensor,map_smul]
  exact congrArg (fun u : q.rep.E ↦ c • u) (show g (project t x) = _ from hf x)

namespace Isometric

variable {v : Witness t.rep} {w : Witness q.rep} (F : Isometric t q v w)

theorem matching : Matches t q F.i := ⟨F.f,F.vectors,F.action⟩

theorem apply_vector (x : X.E) (y : Model t.l) :
    F.f (vector t x y) = vector q x (F.i y) := by
  change F.f (project t (pureTensor x y)) = project q (pureTensor x (F.i y))
  rw [F.vectors,onTensor,CompletedTensor.congr_pure,ContinuousLinearEquiv.refl_apply]

theorem coefficient_eq (h : S.G) (x y : t.rep.E) :
    coefficient w h (F.f x) (F.f y) = coefficient v h x y := by
  rw [coefficient,coefficient,← F.action,F.inner]

end Isometric

end BMSZ.Theory.GoodIntegral
