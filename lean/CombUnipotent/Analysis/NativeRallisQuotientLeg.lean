import CombUnipotent.Analysis.NativeRallisQuotientRegular
import CombUnipotent.Analysis.NativeRallisQuotientProjection
import CombUnipotent.Analysis.NativeRallisQuotientPowers

/-! # Actual classes on both versions of one regular lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.RallisRange
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests BMSZ.Theory.GoodIntegral
open scoped Classical Fibres
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {S A : ClassicalGroup} (a : S.CoverData) (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)
  (hd : A.sig.kind = S.sig.kind.dual) {xs : DualPart}
  (hr : DualPart.RegularDescent xs (finrank ℂ A.V))
  (ht : xs.sum = finrank ℂ S.V) {v : MarkedCycle}
  (hx : (assignment d (DualPart.momentDescent xs (finrank ℂ A.V))).has π v)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {p : Seminorm ℂ (CompletedTensor X (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {k : ℝ} {Φ : A.G → Pairing X V}
  (I : MatrixIntegral A.dg Φ (fun g ↦ Ω.coeff (1,g)) p q k)

include D hn hd hr ht hx in
set_option maxHeartbeats 650000 in
/-- Measure both quotients from the source filtration, keeping the
actual operator in the integral and its quotient map. -/
theorem leg (hp : Projects Ω I π) :
    ∃ z w, (assignment a xs).has (Symplectic.full Ω π) z ∧
      (assignment a xs).has ((Symplectic.target Ω).onQuotient I) w ∧ w ≤ z := by
  have h := regular_power a d D hn hd hr ht hx
  have ha := full_domain (S := S) (A := A) (r := π) Ω
  have := ha.separated
  have hg := genuine_lift (π := π) Ω D hn hd
  obtain ⟨z,hz⟩ := assigned_of_power ha (full_strong π Ω continuous_id) hg h
  obtain ⟨w,hw,hle⟩ := measured_le a I hz hp
  exact ⟨z,w,hz,hw,hle⟩

section
variable {δ : Bool} (γ : UnitaryCharacter A.G) {ys : DualPart}
  [T2Space X]

omit [FirstCountableTopology X] in
/-- A determinant test preserves both the deck sign and the
annihilator, without imposing a line condition on the original class. -/
theorem twisted (hg : InductionStep.Genuine A.native.defining π)
    (h : (assignment d ys).has π v) (he : γ.val = choice A δ) :
    ∃ w, (assignment d ys).has (γ.twist π) w := by
  have hs : InductionStep.Genuine A.native.defining (γ.twist π) := by
    intro hm g he' hn x
    change γ.val g • π g x = -x
    rw [Deck.determinant_test γ he g he',one_smul,hg hm g he' hn x]
  exact assigned_of_power (twist_admits h.2.1 continuous_subtypeVal γ)
    (γ.strong π h.1) hs (determinant_power h γ he)

end

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
