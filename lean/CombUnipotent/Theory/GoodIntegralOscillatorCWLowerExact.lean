import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerUpper

/-! # The closed upper span equals the common lower annihilator -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (e : ∀ r, SiegelResidual.Image P.factors Z B r)

variable (hc : P.s = .Cstar) (hm : SignsMatch Z) (u : ∀ i, Copy P.factors i)
include hc hm

theorem ann_exact :
    ann P Z B e ∅ = (SiegelResidual.upper P.factors u).range.topologicalClosure := by
  have h := SiegelPowers.smaller P hc Z hm
  apply saturated (first_upper P u hc) (lower_chain P Z B e h) (ann_upper P Z B e h u)
  have hb : P.xs.sum % 2 = 0 := by simpa [hc] using P.setup.parity
  rw [both_counts hc P.setup.size hb]
  exact SiegelLength.star P hc (SiegelLength.bounds_all P)

theorem ann_finite (x : (SiegelResidual.factor P.factors).X)
    (hx : FiniteOrbit P.R.native.K.subtype (SiegelResidual.factor P.factors).τ x) :
    x ∈ ann P Z B e ∅ ↔ ∃! y, SiegelResidual.upper P.factors u y = x := by
  rw [ann_exact P Z B e hc hm u]
  have hi : Function.Injective (SiegelResidual.upper P.factors u) :=
    (first_injective P.factors hc).comp (joint_injective P u)
  refine ⟨fun hv ↦ ?_,fun ⟨y,hy,_⟩ ↦ Submodule.le_topologicalClosure _ ⟨y,hy⟩⟩
  obtain ⟨y,hy⟩ := finite_lift (upper_module P.family) (factor_module P.factors)
    (scalar_rank (SiegelResidual.chart P.factors) (factor_module P.factors))
    (SiegelResidual.upper P.factors u) (upper_equivariant P.factors u) x hv hx
  exact ⟨y,hy,fun _ h ↦ hi (h.trans hy.symm)⟩

include e in
theorem full_chain :
    Chain (SiegelResidual.factor P.factors).τ ⊥ ⊤ (P.xs.sum+1) := by
  let v := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  have hl := lower_chain P Z B e (SiegelPowers.smaller P hc Z hm)
  rw [ann_exact P Z B e hc hm v] at hl
  have h := concatenate (first_upper P v hc) hl
  have hb : P.xs.sum % 2 = 0 := by simpa [hc] using P.setup.parity
  rwa [both_counts hc P.setup.size hb] at h

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
