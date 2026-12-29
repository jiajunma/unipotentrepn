import CombUnipotent.LeviExtension.ChartDensity
import CombUnipotent.LeviExtension.RegularFormula

/-! # Recovering the normalized formula from the two intrinsic traces -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open scoped Classical ContDiff ComplexConjugate
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional WavefrontRow

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i k : Cases s xs} {Z : Weak.Diagrams A U R s xs q i} {u : Z.family.Coordinates k}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections U}
  (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
  (a : InducedCharts π σ u ψ Y)

  (w : ClassicalSystem u) (p : WavefrontRow.Pair Z u π Y.τ)

include a in
/-- The two density assertions for the prescribed measures give
precisely the character rules on this chart. -/
theorem regular_inputs_iff :
    RegularInputs r hψ (w.tests u) Y ↔
      CharacterDensity (canonicalMeasure u (w.tests u)).dl (w.tests u).source
        (inducing u π ψ r.genuine hψ) ∧
      CharacterDensity U.dg (w.tests u).target (sectionAction Y) :=
  and_congr (source_density_iff r hψ w).symm (target_density_iff r hψ a w).symm

variable (hs : CharacterDensity (canonicalMeasure u (w.tests u)).dl (w.tests u).source
    (inducing u π ψ r.genuine hψ))
  (ht : CharacterDensity U.dg (w.tests u).target (sectionAction Y))
include a hs ht

/-- A comparison on all smooth compactly supported tests obtained
from the two intrinsic traces and locally integrable densities. -/
theorem density_formula : (chart_character r hψ (w.tests u) p).p.Formula :=
  regular_formula r hψ a w p ((regular_inputs_iff r hψ a w).mpr ⟨hs,ht⟩)

/-- With the two single limits in matched coordinates, this gives
the wavefront equation without any choice of scalar probes. -/
theorem density_top (h : Setup s xs q)
    (l : (chart_character r hψ (w.tests u) p).SingleLimits) :
    WavefrontEquation (WavefrontRow.model Z u p) :=
  regular_top r hψ a w p ((regular_inputs_iff r hψ a w).mpr ⟨hs,ht⟩) h l

end BMSZ.Theory.LeviExtension
