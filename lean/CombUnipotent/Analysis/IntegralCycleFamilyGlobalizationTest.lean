import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationActual
import CombUnipotent.Analysis.IntegralCycleFamilyCompletionSeries

/-! # The strict comparison for the family of oscillator diagrams -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {i : Cases s xs} (T : Weak.Diagrams A U R s xs q i)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
attribute [local instance] StarExact.full_smul

set_option maxHeartbeats 1100000 in
/-- The strict form of the residual sequence on the actual tests.
The compact dual of the induced representation comes from the principal
series comparison. The weak domain supplies both differentials. -/
theorem strict_test
    {a b : Signs × Bool → Three}
    (D : Tests A.dg R.dk R.native.K.subtype T.family.j T.family.ι T.family.W
      (coefficients π J) T.family.action q v a b)
    (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (Z : T.family.Residue (Lower xs))
    {L : Principal R} {Y : Principal U}
    {f : (∀ k, T.family.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hC : s = .Cstar)
    (hp : T.family.Induces π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct T.family.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hc : Globalization.Extends (T.phase i).target (piAct fun k ↦ (D k).out) Y.τ) :
    ThirdQuotient (piAct fun k ↦ (D k).out) Y.τ
      (piAct fun r ↦ ⇑(Z.lifts π r)) := by
  have := A.right
  have htests := WeakAC.test_sum fun k ↦ (D k).cycle
  have hclosed := Globalization.closed (d := (T.phase i).target)
    (xs := doubledOrbit s xs (q.1+q.2)) htests hp.cycle Y.compact hc
  exact D.third (H := fun r ↦ (Z.H r).G) (l := Z.l) (m := Z.m) (n := Z.n)
    (B := fun r ↦ (Z.d r).first) (C := fun r ↦ (Z.d r).second)
    (O := fun r ↦ (Z.d r).ambient)
    (Z.splits h hv hμ hC i) R.native.separates L.compact hp.cell hi hf hsurj
    (Lower.open_projection Z (L := ⟨L.X,L.τ⟩) p hsurj) hk he hclosed

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
