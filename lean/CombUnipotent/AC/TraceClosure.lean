import CombUnipotent.AC.TraceIdentification
import CombUnipotent.Analysis.IntegralThetaIdeal
import CombUnipotent.Analysis.IntegralCycleFamilyNilCharacteristic

/-! # Transporting Zariski closure to matrices and detecting nilpotence -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


open MvPolynomial

/-- Every ambient matrix polynomial pulls back to a polynomial in Lie evaluations. -/
theorem pull_polynomial (Q : ClassicalSpace V) (p : Poly V) :
    ∃ q : MvPolynomial (matrixLie Q) ℂ, ∀ ξ : Dual ℂ (matrixLie Q),
      eval ξ q = ev (matrix Q ξ) p := by
  let e := Module.evalEquiv ℂ (matrixLie Q)
  let f := fun a : Coordinate V ↦ e.symm (a.comp (matrix Q))
  refine ⟨rename f p,fun ξ ↦ ?_⟩
  rw [eval_rename]
  have he : ⇑ξ ∘ f = fun a : Coordinate V ↦ a (matrix Q ξ) :=
    funext fun a ↦ LinearMap.congr_fun (e.apply_symm_apply (a.comp (matrix Q))) ξ
  rw [he]
  rfl

theorem matrix_vanish {S : Set (Dual ℂ (matrixLie Q))}
    {ξ : Dual ℂ (matrixLie Q)} (h : ξ ∈ AV.closure S) (p : Poly V)
    (hp : ∀ η ∈ S, ev (matrix Q η) p = 0) : ev (matrix Q ξ) p = 0 := by
  obtain ⟨q,hq⟩ := pull_polynomial Q p
  rw [← hq]
  exact h q (fun η hη ↦ by rw [hq]; exact hp η hη)

theorem matrix_closure {S : Set (Dual ℂ (matrixLie Q))} {ys : DualPart}
    (h : ∀ η ∈ S, matrix Q η ∈ shape Q ys) :
    AV.closure S ⊆ tracePoint Q '' shapeClosure Q ys := by
  let := Zariski.topology (Module.End ℂ V)
  intro ξ hξ
  refine ⟨matrix Q ξ,?_,recover _⟩
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨f,hf,hn,hs⟩ := hu _ hU
  obtain ⟨p,hp⟩ := write_poly hf
  by_contra hempty
  apply hn
  rw [← hp]
  refine matrix_vanish hξ p fun η hη ↦ ?_
  rw [hp]
  exact by_contra fun he ↦ hempty ⟨_,hs _ he,h η hη⟩

/-- The null cone condition on the dual forces the defining matrix to be nilpotent. -/
theorem nilpotent {ξ : Dual ℂ (matrixLie Q)} (h : 0 ∈ AV.closure ((data Q).coadjoint ξ)) :
    matrix Q ξ ^ finrank ℂ V = 0 := by
  apply Stabilizer.FamilyBounds.NilSupport.nilpotent
  intro p hp hinv
  have hz := matrix_vanish (Q := Q) h (p - C (ev (matrix Q ξ) p)) (by
    intro η hη
    obtain ⟨g,hg⟩ := coadjoint (Q := Q) hη
    rw [hg,map_sub,hinv]
    simp only [ev,eval_C,sub_self])
  rw [map_zero,map_sub,hp,ev,eval_C,zero_sub,neg_eq_zero] at hz
  exact hz

end BMSZ.AC.ClassicalOrbit
