import CombUnipotent.LeviExtension.ChartFormula
import CombUnipotent.LeviExtension.SectionBound

/-! # Top coefficients from single-group expansions on the given sections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open WavefrontRow.Incidence.Germs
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

  (d : TraceTests u) (p : WavefrontRow.Pair Z u π Y.τ)

variable {D : LocalData} [hAsymptotics : Fact (LocalData.AsymptoticsOn D)]
  [hNuclearTrace : Fact (LocalData.NuclearTraceOn D)]
  [hKernelExpansion : Fact (LocalData.KernelExpansionOn D)] (V : VectorSection u ψ π Y)

/-- Fix the actions before applying single-group asymptotics. The
parabolic has just the one normalized model built from this character. -/
def chart_character : ScopedCharacter where
  J := WavefrontRow.model Z u p
  L := Levi u
  G := U.G
  p := d.parabolic u (fun _ : Unit ↦ inducing u π ψ r.genuine hψ)
    (fun _ ↦ sectionAction Y)
  π _ := inducing u π ψ r.genuine hψ
  ρ _ := sectionAction Y

/-- The ordinary character expansions and the independently proved
trace equality give the limit in Appendix A.3. -/
theorem chart_top (h : Setup s xs q) (t : TraceInputs r hψ a d D V)
    (g : chart_character r hψ d p ∈ D.germs) :
    WavefrontEquation (WavefrontRow.model Z u p) :=
  (chart_character r hψ d p).equation (ranges u h).1 (middle_dimension u h)
    (ranges u h).2 (chart_formula r hψ a d V t) (fun x ↦ ⟨x,rfl⟩)
    (hAsymptotics.out _ g)

end BMSZ.Theory.LeviExtension
