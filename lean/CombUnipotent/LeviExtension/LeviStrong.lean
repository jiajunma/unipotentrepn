import CombUnipotent.LeviExtension.ChartRegular
import CombUnipotent.Theory.WavefrontColumnDelta

/-! # Strong continuity of the inducing action on the Levi image -/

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

  (d : TraceTests u)


include d in
omit [FirstCountableTopology E] [CompleteSpace E] [PolynormableSpace ℂ H] in
/-- Continuity of the unweighted action on the actual Levi image.
Pull back through the quotient map and divide by the half modulus. -/
theorem inducing_strong (x : E) :
    Continuous fun l ↦ (inducing u π ψ r.genuine hψ).act l x := by
  apply (embedding_quotient u d (canonicalMeasure u d)).continuous_iff.mpr
  have hc : Continuous (fun z : LeviCover u ↦ includeBlock u z.2) :=
    (continuous_subtypeVal.comp continuous_snd).subtype_mk _
  have hw := (weight_continuous u d).comp (embedding_quotient u d (canonicalMeasure u d)).continuous
  have hn (l : LeviCover u) :
      ((Real.sqrt (delta u ((embed u).rangeRestrict l))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (delta_pos u _)).ne'
  have hχ : Continuous (fun l : LeviCover u ↦ linearCharacter u ψ l.2) := by
    apply (((block_continuous u ψ hψ).comp hc).div hw hn).congr
    intro l
    apply (div_eq_iff (hn l)).mpr
    rw [mul_comm,delta_apply]
    rfl
  simp only [Function.comp_def,inducing_apply]
  have hv : Continuous (fun l : LeviCover u ↦ π l.1 x) := (r.strong x).comp continuous_fst
  have h := hχ.smul hv
  exact h

end BMSZ.Theory.LeviExtension
