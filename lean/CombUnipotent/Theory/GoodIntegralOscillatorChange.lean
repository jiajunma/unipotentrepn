import CombUnipotent.Theory.GoodIntegralOscillatorCriterion
import CombUnipotent.Analysis.IntegralTenTransport

/-! # Transport between normalized oscillator models on the same real forms -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

variable {m : ℕ} {Ψ : Oscillator (R.G × S.G) m}
  (T : Model n ≃L[ℂ] Model m) (h : ∀ g x, T ((Ω.atPoint g).op x) = (Ψ.atPoint g).op (T x))

def descend : Space Ω →L[ℂ] Space Ψ :=
  (relations (Symplectic.source Ω)).liftQL
    ((proj (Symplectic.source Ψ)).comp T.toContinuousLinearMap) fun _ hx ↦
      (Submodule.Quotient.mk_eq_zero _).mpr
        (map_relations (a := Symplectic.source Ω) (b := Symplectic.source Ψ)
          T.toContinuousLinearMap (fun g x ↦ h (1,g) x) hx)

theorem descend_mk (x : Model n) :
    descend T h (proj (Symplectic.source Ω) x) = proj (Symplectic.source Ψ) (T x) := rfl

include h in
theorem symm (g) (x) :
    T.symm ((Ψ.atPoint g).op x) = (Ω.atPoint g).op (T.symm x) := by
  apply T.injective
  rw [T.apply_symm_apply,h,T.apply_symm_apply]

theorem leftInverse : Function.LeftInverse (descend T.symm (symm T h)) (descend T h) := by
  intro x
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
  exact congrArg (proj (Symplectic.source Ω)) (T.symm_apply_apply v)

theorem surjective : Function.Surjective (descend T h) := by
  intro y
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source Ψ)).mkQ_surjective y
  exact ⟨proj (Symplectic.source Ω) (T.symm v),
    congrArg (proj (Symplectic.source Ψ)) (T.apply_symm_apply v)⟩

theorem intertwines (g) (x) :
    descend T h (residual Ω g x) = residual Ψ g (descend T h x) := by
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
  exact congrArg (proj (Symplectic.source Ψ)) (h (g,1) v)

structure Conclusion (Ω : Oscillator (R.G × S.G) n) : Prop where
  nonzero : Nontrivial (Space Ω)
  unitary : Unitarizable Ω
  simple : Positive.Irreducible (trivialFull Ω)

include h in
theorem change (q : Conclusion Ω) : Conclusion Ψ := by
  obtain ⟨B,hb⟩ := q.unitary
  have := q.nonzero
  have h' := symm T h
  have hu := pull_unitary (t := residual Ψ) (r := residual Ω) hb
    (leftInverse T.symm h').injective (intertwines T.symm h')
  refine ⟨(leftInverse T h).injective.nontrivial,⟨_,hu⟩,?_⟩
  exact push_irreducible (t := residual Ω) (r := residual Ψ)
    q.simple (surjective T h) (intertwines T h)

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
