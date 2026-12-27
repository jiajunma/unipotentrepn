import CombUnipotent.Theory.GoodIntegralFormula

/-! # Strict positivity on elementary classes and the surviving growth exponent -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

/-- A continuous identity on the elementary classes extends to the full lift
when the locus where it holds is closed and closed under addition. -/
theorem induction (T : Theta S X n) {P : T.rep.E → Prop} (z : T.rep.E)
    (hc : IsClosed {u | P u}) (hp : ∀ x y, P (vector T x y))
    (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  obtain ⟨a,rfl⟩ := (differences T.Ω T.input).mkQ_surjective z
  exact CompletedTensor.induct (P := fun x ↦ P (project T x)) a
    (hc.preimage (project T).continuous) hp
    (fun x y hx hy ↦ by rw [map_add]; exact ha _ _ hx hy)

theorem survives (h : Nontrivial T.rep.E) : ∃ x y, vector T x y ≠ 0 := by
  by_contra! he
  obtain ⟨z,hz⟩ := exists_ne (0 : T.rep.E)
  exact hz (induction T z (P := (· = 0)) isClosed_singleton he
    (fun _ _ hx hy ↦ by rw [hx,hy,add_zero]))

theorem growth (b : Witness X) :
    ∃ (U : Coord A.sig.rank → ℝ) (p q : Seminorm ℂ X.E), Continuous p ∧ Continuous q ∧
      IsBounded A.sig.kind.mult A.order A.native.profile U ∧
      ∀ g x y, ‖coefficient b g x y‖ ≤ p y * q x * U (A.native.coord g) := by
  obtain ⟨U,p,q,_,hu,hp,hq,hb⟩ := b.bound.control A.native.hc.pos
  exact ⟨U,p,q.comp b.conjugation.toLinearMap,hp,hq.comp b.conjugation.continuous,hu,
    fun g x y ↦ hb g y (b.conjugation x)⟩

namespace Descends

variable {w : Witness T.rep} (D : Descends I w)
include D

theorem strict (x : X.E) (y : Model T.l) :
    0 < (∫ g, integrand T b 1 x y x y g ∂A.dg).re ↔ vector T x y ≠ 0 := by
  have h := D.matrix 1 x y x y
  rw [map_one,one_mul,coefficient,map_one] at h
  change metric w (vector T x y) (vector T x y) = _ at h
  rw [← h]
  refine ⟨fun he hz ↦ ?_,w.form.positive _⟩
  rw [hz,map_zero] at he
  exact (lt_irrefl (0 : ℝ)) he

theorem positive (h : Nontrivial T.rep.E) :
    ∃ x y, 0 < (∫ g, integrand T b 1 x y x y g ∂A.dg).re := by
  obtain ⟨x,y,hxy⟩ := survives (T := T) h
  exact ⟨x,y,(D.strict x y).mpr hxy⟩

end Descends

end BMSZ.Theory.GoodIntegral
