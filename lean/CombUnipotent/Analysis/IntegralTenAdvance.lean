import CombUnipotent.Analysis.IntegralTenCategory

/-! # The induction step with the very same integral as in the cycle comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

/-- The distinguished equivalence is the identity on representatives. -/
def Identifies {b : Witness X} (Λ : T.Integral b) :=
  ∃ e : T.space ≃L[ℂ] (CompletedTensor X.E (Model T.l) ⧸ Λ.matrix.form.ker),
    (∀ z, e ((differences T.Ω T.input).mkQ z) = Λ.matrix.form.ker.mkQ z) ∧
    ∀ g z, e (T.output g z) = T.quotient b Λ g (e z)

theorem induction_step (D : T.Theory) (hp : Predecessor A) (h : Result X)
    {b : Witness X} {Λ : T.Integral b} (M : T.Matching b Λ) :
    Result T.rep ∧ T.Identifies Λ := by
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hz := T.central D.central h.central
  have hu := D.howe h.nonzero (T.input_simple h.simple) (T.input_genuine h.genuine)
  obtain ⟨hl,hb⟩ := T.positive_bound b hp Λ
  obtain ⟨C,j,hj,hh,_,he⟩ :=
    oscillator_step (dk := (Measure.haar (G := S.native.K)).inv) D.cat.primitive T.compat hz T.after_sq S.add
      D.good D.cat.cont D.cat.separates hu D.finite M.full M.integral M.equal M.visible
      b.dense hl hb
  have hc : @CompleteSpace T.rep.E (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (differences T.Ω T.input).toAddSubgroup
  refine ⟨⟨hh.nonzero,hh.simple,?_,T.genuine,hh.cycle,hh.visible,hz,hh.ann,hc⟩,he⟩
  let W := CompletedTensor b.U (Model T.l) ⧸ Λ.matrix.form.flip.ker
  exact ⟨{ U := W
           pair := C
           dual := weightedDual T.after.val ((Symplectic.target T.Ω).onRight Λ.matrix)
           paired := hh.paired
           conjugation := j
           dense := hj
           form := hh.positive
           bound := hh.growth }⟩

/-- Given the cycle computation for each realization, the next stage
exists and needs no new analytic estimate as an input. -/
theorem advance (D : T.Theory) (hp : Predecessor A) (h : Result X)
    (hm : ∀ b : Witness X, ∀ Λ : T.Integral b, Nonempty (T.Matching b Λ)) :
    Result T.rep := by
  obtain ⟨b⟩ := h.unitary
  obtain ⟨Λ⟩ := T.integral_exists b hp
  obtain ⟨m⟩ := hm b Λ
  exact (T.induction_step D hp h m).1

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
