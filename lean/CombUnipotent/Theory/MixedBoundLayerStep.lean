import CombUnipotent.Theory.MixedBoundLayerWitness

/-! # The complete integral induction step from one-sided growth bounds -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open Analysis.StarExact MeasureTheory
open _root_.ILS Orbit.MYD

open RadialPolynomial Analysis.Heisenberg
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

variable {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x)
  {b : Witness X} {Λ : T.Integral b}

variable {D : LocalData} [LocalAssumptions D] (u : OrbitFrame S)
  (P : Central.Parameters D S) (d : S.toClassicalGroup.CoverData)
  (hcy : S.cycles = lines d u.orbit) (ho : OrbitInput S.rows (root S.sig.kind))
  (e : Estimates u P) (hp : Predecessor A)

include u P d hcy ho e hp in
set_option maxHeartbeats 1400000 in
theorem theta_step (a : P.Action) (he : S.ideal = P.left)
    (c : T.Central) (hu : JointHowe T.Ω T.input) (h : Result X)
    (M : T.Matching b Λ) : Result T.rep ∧ T.Identifies Λ := by
  have hz := T.central c h.central
  have hi := theta_identifies T u P d hcy ho e hp hz M
  obtain ⟨w⟩ := theta_witness T hp hi
  have ht : S.cycles.has T.output S.cycle := M.equal.2.1 ▸ M.full
  have hn := InductionStep.Associated.nonzero ht M.visible
  have ht' := ht
  rw [hcy] at ht'
  obtain ⟨F,f,_⟩ := FamilyBounds.ranks d ht'.1
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hs (y : T.space) : Continuous fun k : S.native.K ↦ T.output (S.native.K.subtype k)⁻¹ y :=
    (T.rep.strong y).comp continuous_subtypeVal.inv
  have ha := irreducible_of_good (X := T.rep.E) (t := T.rep.π) (dk := (Measure.haar (G := S.native.K)).inv)
    T.complete hs S.native.separates f ((full_howe hu).twist T.after)
    (T.filtered_finite f) w.form
  have heq := (good_lemma_10_8 u P a T.rep d ho.dualOrbit e T.complete
    hn ha hz T.genuine ht'.1 ho he).1
  exact ⟨⟨hn,ha,⟨w⟩,T.genuine,ht,M.visible,hz,heq,T.complete⟩,hi⟩


include u P d hcy ho e hp in
theorem advance (a : P.Action) (he : S.ideal = P.left)
    (c : T.Central) (hu : RowFrame.Quotients T) (h : Result X)
    (hm : ∀ b : Witness X, ∀ Λ : T.Integral b, Nonempty (T.Matching b Λ)) :
    Result T.rep := by
  obtain ⟨b⟩ := h.unitary
  obtain ⟨Λ⟩ := T.integral_exists b hp
  obtain ⟨w⟩ := hm b Λ
  exact (theta_step T u P d hcy ho e hp a he c
    (hu h.nonzero (T.input_simple h.simple) (T.input_genuine h.genuine)) h w).1

end BMSZ.Theory.MixedBound
