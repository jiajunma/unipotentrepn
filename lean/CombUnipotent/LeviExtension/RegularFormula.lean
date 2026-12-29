import CombUnipotent.LeviExtension.ChartWindow
import CombUnipotent.LeviExtension.ChartBifinite

/-! # Top characters via finite rank traces and individual limits -/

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

include a

/-- The ordinary compactly supported smooth test spaces provide the
test convention and the normalized radical integral. -/
theorem regular_formula (t : RegularInputs r hψ (w.tests u) Y) :
    (chart_character r hψ (w.tests u) p).p.Formula :=
  ((w.tests u).formula_iff u (fun _ : Unit ↦ inducing u π ψ r.genuine hψ)
    (fun _ ↦ sectionAction Y)).mpr
    (fun _ ↦ regular_trace r hψ a (w.tests u) p t (w.convention u))

/-- The two single-group limits use the Haar normalization and radical
shift specified by the same isotropic flag. -/
theorem regular_top (t : RegularInputs r hψ (w.tests u) Y)
    (h : Setup s xs q) (l : (chart_character r hψ (w.tests u) p).SingleLimits) :
    WavefrontEquation (WavefrontRow.model Z u p) := by
  have ho := single_chart r hψ (w.tests u) p t.1.1 (fun φ ↦ φ.prop.1) h l
  exact (chart_character r hψ (w.tests u) p).equation
    (ranges u h).1 (middle_dimension u h) (ranges u h).2
    (regular_formula r hψ a w p t) (fun x ↦ ⟨x,rfl⟩) ho

end BMSZ.Theory.LeviExtension
