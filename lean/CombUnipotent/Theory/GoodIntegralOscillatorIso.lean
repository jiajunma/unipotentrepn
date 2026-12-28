import CombUnipotent.Theory.GoodIntegralOscillatorReverse

/-! # The isometric exchange between the smooth reverse quotient and the full lift -/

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

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

open Heisenberg.TensorIdentification
attribute [local instance] dk_inv inv

namespace Average

namespace Reverse

attribute [local instance] CompletedTensor.polynormable

variable {X : Product l m ≃L[ℂ] Model n}
  {P : Pairing (Product l m) (Product l m)}
  (T : Ambient (move X d.ambient d.j) P S.dg)

variable (h : UnitaryForm (fun g ↦ residual d.ambient g) (haar d ha))
include T h

theorem kernel : (Symplectic.Rallis.projection P X).ker =
    relations (Symplectic.source d.ambient) := by
  ext x
  rw [LinearMap.mem_ker,← Submodule.Quotient.mk_eq_zero]
  have he := isometry d ha T h x x
  let p := proj (Symplectic.source d.ambient)
  change Symplectic.Rallis.projection P X x = 0 ↔ p x = 0
  change metric d ha T h _ _ = haar d ha (p x) (p x) at he
  constructor
  · intro hz
    by_contra hn
    have hp := h.positive _ hn
    rw [← he,hz] at hp
    simp at hp
  intro hz
  by_contra hn
  have hp := (unitary d ha T h).positive _ hn
  rw [he,hz] at hp
  simp at hp

theorem stage :
    Stage (Symplectic.source d.ambient) (Symplectic.target d.ambient).act
      (Symplectic.Rallis.projection P X) T.left := by
  refine ⟨P.ker.mkQ_surjective.comp X.symm.surjective,
    P.ker.isOpenMap_mkQ.comp X.symm.isOpenMap,kernel d ha T h,?_⟩
  intro g x
  change P.ker.mkQ (X.symm (d.ambient.move.left g x)) = T.left g (P.ker.mkQ (X.symm x))
  rw [Ambient.left_mk]
  simp only [move,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

theorem iso :
    ∃ e : Space d.ambient ≃L[ℂ] (Product l m ⧸ P.ker),
      (∀ x, e (proj (Symplectic.source d.ambient) x) = P.ker.mkQ (X.symm x)) ∧
      (∀ g z, e (residual d.ambient g z) = T.left g (e z)) ∧
      ∀ x y, metric d ha T h (e x) (e y) = haar d ha x y := by
  obtain ⟨e,hm,he⟩ := (stage d ha T h).iso (commutes d.ambient)
  refine ⟨e,hm,he,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective y
  rw [hm,hm]
  exact isometry d ha T h a b

end Reverse
end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
