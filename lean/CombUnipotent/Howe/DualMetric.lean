import CombUnipotent.Howe.DualConjugate
import CombUnipotent.Howe.IterateAll

/-!
# Lifting each prescribed unitary structure

The normalization in JAMS (6.9) is fixed on the entire completed
tensor product. It determines the form and the conjugate isomorphism
of the two radical quotients, even for a reducible input.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Heisenberg.TensorIdentification

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
variable {μ : ℝ}

theorem input_iff : D.InputBound μ ↔ HasOrder Q.source X μ := by
  refine ⟨fun h ↦ ⟨D.Y,D.J,D.paired,h⟩,?_⟩
  rintro ⟨Y,J,b,h⟩
  exact (b.order_iff D.paired μ).mp h

variable (a : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ)
  {F : Form X.V} (u : UnitaryForm (fun g ↦ operators X g) F)

include a h in
theorem positive_for :
    OscillatorLift Q.ω (operators X) (D.paired.realizeForm u) D.matrix := by
  have he : realize D.J (D.paired.realizeForm u) = F := by
    ext x y
    exact D.paired.realizeForm_value u y x
  apply Q.positive D.matrix a.margins.2.2.1 (D.over a (D.input_iff.mpr h))
    D.paired.left.strong (D.paired.realizeForm_bijective u).2.denseRange
  rwa [he]

def metric (a : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ)
    (u : UnitaryForm (fun g ↦ operators X g) F) : Form D.left.V :=
  (D.positive_for a h u).form.choose

theorem metric_unitary : UnitaryForm (fun g ↦ operators D.left g) (D.metric a h u) :=
  (D.positive_for a h u).form.choose_spec.1

theorem metric_class (z w : CompletedTensor X.V (Model Q.dim)) :
    D.metric a h u (D.matrix.form.ker.mkQ z) (D.matrix.form.ker.mkQ w) =
      D.matrix.form w (CompletedTensor.conjMap (D.paired.realizeForm u) conjugation z) :=
  (D.positive_for a h u).form.choose_spec.2.1 z w

theorem metric_pure (x y : X.V) (v t : Model Q.dim) :
    D.metric a h u (D.matrix.form.ker.mkQ (pureTensor x v))
      (D.matrix.form.ker.mkQ (pureTensor y t)) =
      ∫ g, F x (X.act g y) * Q.ω.coeff (1,g) t (bar v) ∂m := by
  refine ((D.positive_for a h u).form.choose_spec.2.2 x v y t).trans ?_
  simp only [D.paired.realizeForm_value u]
  rfl

theorem metric_unique (K : Form D.left.V)
    (e : ∀ z w, K (D.matrix.form.ker.mkQ z) (D.matrix.form.ker.mkQ w) =
      D.matrix.form w (CompletedTensor.conjMap (D.paired.realizeForm u) conjugation z)) :
    K = D.metric a h u := by
  ext x y
  obtain ⟨z,rfl⟩ := D.matrix.form.ker.mkQ_surjective x
  obtain ⟨w,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  exact (e z w).trans (D.metric_class a h u z w).symm

theorem metric_conjugation (z : CompletedTensor X.V (Model Q.dim)) :
    D.pairing.realizeForm (D.metric_unitary a h u) (D.matrix.form.ker.mkQ z) =
      D.matrix.form.flip.ker.mkQ (CompletedTensor.conjMap (D.paired.realizeForm u) conjugation z) := by
  apply Contragredient.dual_separates _ D.pairing
  intro y
  obtain ⟨w,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  exact (D.pairing.realizeForm_value (D.metric_unitary a h u)
    (D.matrix.form.ker.mkQ w) (D.matrix.form.ker.mkQ z)).trans (D.metric_class a h u z w)

end IntegralModel
end BMSZ.Howe.SmoothTower
