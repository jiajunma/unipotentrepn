import CombUnipotent.Howe.ProjectionPainted
import CombUnipotent.Homogeneous.PaintFibre
import CombUnipotent.Analysis.IntegralCycleFamilySubquotient
import CombUnipotent.Analysis.IntegralTenConclusion

/-!
# The marked cycle and annihilator of the full smooth row

Use the stabilizer lines over the orbit belonging to the painting
on both sides of the projection. The two one-sided estimates suffice.
The occurrence of the prescribed infinitesimal character and the
primitive ideal inputs of Lemma 10.8 are explicit.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

abbrev rowCycles : Associated.{0} (TargetGroup p).G :=
  FamilyBounds.lines (cover p.kind p.sign) (SquareRoot.orbit p)

variable {v w : MarkedCycle}

theorem painted_bounds
    (hf : (rowCycles p).has (operators (row_rep P p)) v)
    (hi : (rowCycles p).has (operators (afterIntegral p D)) w)
    (upper : v ≤ p.cycle) (lower : p.cycle ≤ w) :
    v = p.cycle ∧ w = p.cycle ∧ w ≠ 0 := by
  have le := row_le P p D hf hi
  have e := le_antisymm (le.trans upper) lower
  exact ⟨le_antisymm upper (lower.trans le),e,e.symm ▸ Homogeneous.paint_ne p⟩

variable {R : Type} [Ring R] [Algebra ℂ R] {Z : Type} {z : Center (TargetGroup p).sig Z R}
  {B : Directions (TargetGroup p).G R} {d : R →ₐ[ℂ] Module.End ℂ (row_rep P p).V}
  {I : Set R} {O : OrbitRanks (TargetGroup p).V (SquareRoot.orbit p)}

theorem painted_character (s : (row_rep P p.tail).Simple)
    (a : HasOrder Q.source (prior P p) (order p.tail))
    {H : Positive.Form (prior P p).V}
    (u : Positive.UnitaryForm (fun g ↦ operators (prior P p) g) H)
    (pr : Primitive (rowCycles p) B (TargetGroup p).native.K.subtype z.incl
      (z.character (x :: xs)) I ((TargetGroup p).native.paths Q.target.finite) O)
    (hd : Compatible B (operators (row_rep P p)) d)
    (hz : Infinitesimal d z.incl (z.character (x :: xs)))
    (hf : (rowCycles p).has (operators (row_rep P p)) v)
    (hi : (rowCycles p).has (operators (afterIntegral p D)) w)
    (upper : v ≤ p.cycle) (lower : p.cycle ≤ w) :
    let L : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    let J := L.comp (project P p D).toLinearMap
    Conclusion (rowCycles p) p.cycle (operators (row_rep P p)) d I
      (TargetGroup p).native.geometry (TargetGroup p).sig.kind.mult (order p)
      (TargetGroup p).native.profile (operators (rightStep p D)) J (fullMetric P p D a u) ∧
    (afterIntegral p D).Simple ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D := by
  have hc : CasselmanWallach Q.target (operators (row_rep P p)) := row_smooth P p
  have := hc.poly
  have := hc.count
  have hv := visible_of_primitive (X := row_rep P p) pr hd hz (rowKernel P p D)
  obtain ⟨e,_,n⟩ := painted_bounds P p D hf hi upper lower
  have uy := (prior_unitary P p).mp ((form_iff _).mpr ⟨H,u⟩)
  obtain ⟨_,b,_,_,hj,l,hs,_⟩ := painted_projection P p D s uy ((prior_order P p).mp a)
    hf hi n hv (upper.trans lower)
  obtain ⟨hu,hj',hg⟩ := painted_metric P p D a u hf hi hv (upper.trans lower)
  rw [e] at hf
  have ha := pr.lemma_10_8 (dk := (TargetGroup p).dk) hc.complete
    (fun y ↦ (hc.strong y).comp continuous_subtypeVal.inv) (TargetGroup p).native.separates
    hf hs.1 hs.2 hd hz
  exact ⟨⟨hs.1,hs.2,hu,hf,ha.2,ha.1,hj'.pairing,hg⟩,b,D.injective_iff.mp hj,l⟩

end BMSZ.Theory.Paper.Howe
