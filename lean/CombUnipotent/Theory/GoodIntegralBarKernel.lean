import CombUnipotent.Theory.GoodIntegralBar

/-! # The positive form and the quotient action after conjugate duality -/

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

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

variable (I : T.Integral b) (J : T.Integral (Bar.witness b))

theorem bar_hermitian :
    realize I.matrix.form (conjMap b.conjugation conjugation) =
      realize J.matrix.form (conjMap (Bar.witness b).conjugation conjugation) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [realize_apply,realize_apply,bar_form I J,bar_conj]

theorem bar_kernel : I.matrix.form.ker = J.matrix.form.ker := by
  have h₁ := CompletedTensor.conjMap_dense b.conjugation
    (conjugation (l := T.l)) b.dense conjugation_dense
  have h₂ := CompletedTensor.conjMap_dense (Bar.witness b).conjugation
    (conjugation (l := T.l)) (Bar.witness b).dense conjugation_dense
  rw [← realize_flip_ker I.matrix.continuous_form h₁,
    ← realize_flip_ker J.matrix.continuous_form h₂,bar_hermitian I J]

theorem bar_descends (w : Witness T.rep) : Descends I w ↔ Descends J w := by
  unfold Descends
  simp only [bar_form I J,bar_conj]

theorem bar_cycle {v : ILS.MarkedCycle} :
    S.cycles.has ((Symplectic.target T.Ω).onQuotient J.matrix) v →
    S.cycles.has ((Symplectic.target T.Ω).onQuotient I.matrix) v :=
  Theta.same_action (bar_kernel I J).symm (π := fun g ↦ (Symplectic.target T.Ω).onTensor X.E g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def bar_matching {P : Program S A} (r : T.Twists P) (a : T.Ambient P (Bar.witness b)) :
    T.Matching b I :=
  Theta.Reads.matching (T := T) (Λ := I) (P := P) (f := a.first)
    ⟨r.input,r.output,a.full,bar_cycle I a.matrix a.integral⟩
    (a.comparison.equalities P.setup P.member)

end BMSZ.Theory.GoodIntegral
