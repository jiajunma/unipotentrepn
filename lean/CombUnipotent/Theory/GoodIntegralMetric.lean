import CombUnipotent.Analysis.IntegralTenAll

/-! # The chosen Haar integral on the full smooth theta lift -/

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

abbrev metric (w : Witness X) : Positive.Form X.E := realize w.pair w.conjugation

abbrev project (T : Theta S X n) : CompletedTensor X.E (Model T.l) →L[ℂ] T.rep.E :=
  (differences T.Ω T.input).mkQL

/-- The formula on completed tensors, with exactly the conjugate-linear
first variable of Section 6. The witness includes the sharp bound on
the full lift needed as input for the next row. -/
def Descends (I : T.Integral b) (w : Witness T.rep) : Prop :=
  ∀ x y, metric w (project T x) (project T y) =
    I.matrix.form y (conjMap b.conjugation conjugation x)

theorem kernel (h : T.Identifies I) :
    I.matrix.form.ker = differences T.Ω T.input := by
  obtain ⟨e,hm,_⟩ := h
  ext x
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.Quotient.mk_eq_zero]
  change I.matrix.form.ker.mkQ x = 0 ↔ (differences T.Ω T.input).mkQ x = 0
  rw [← hm, map_eq_zero_iff e e.injective]

theorem descends (ha : Predecessor A) (h : T.Identifies I) :
    ∃ w : Witness T.rep, Descends I w := by
  obtain ⟨e,hm,he⟩ := h
  obtain ⟨hl,hb⟩ := T.positive_bound b ha I
  obtain ⟨j,hj,hu,hj'⟩ := realized_quotient hl b.dense
  let E := e.toContinuousLinearMap
  have hg (g x) : E (T.rep.π g x) = T.quotient b I g (E x) := he g x
  let R := Symplectic.target T.Ω
  let W := CompletedTensor b.U (Model T.l) ⧸ I.matrix.form.flip.ker
  let w : Witness T.rep := {
    U := W
    pair := (Pairing.reduce I.matrix.form).comp E.toLinearMap
    dual := weightedDual T.after.val (R.onRight I.matrix)
    paired := pull_paired (weighted_paired T.after.val (paired R I.matrix))
      e.injective e.surjective hg
    conjugation := j.comp E
    dense := hj.comp e.surjective.denseRange j.continuous
    form := pull_unitary (twist_unitary T.after hu) e.injective hg
    bound := pull_bound ((T.after.bounded _ _).mpr hb) hg }
  refine ⟨w,fun x y ↦ ?_⟩
  change Pairing.reduce I.matrix.form (e ((differences T.Ω T.input).mkQ y))
      (j (e ((differences T.Ω T.input).mkQ x))) = _
  rw [hm,hm,hj']
  rfl

end BMSZ.Theory.GoodIntegral
