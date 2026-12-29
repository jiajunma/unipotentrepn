import CombUnipotent.LeviExtension.CharacterDensity
import CombUnipotent.LeviExtension.LeviStrong

/-! # The two genuine actions and their character densities -/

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

  (w : ClassicalSystem u)


omit [PolynormableSpace ℂ H] in
/-- The source rule is the finite rank character theorem with the
Haar measure on the actual Levi image, fixed by disintegration. -/
theorem source_density_iff :
    CharacterDensity (canonicalMeasure u (w.tests u)).dl (w.tests u).source
        (inducing u π ψ r.genuine hψ) ↔
      (regular_source r hψ (w.tests u)).Valid := by
  let τ := inducing u π ψ r.genuine hψ
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let : PolynormableSpace ℂ τ.V := inferInstanceAs (PolynormableSpace ℂ E)
  let : FirstCountableTopology τ.V := inferInstanceAs (FirstCountableTopology E)
  have hc : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  exact density_iff (π := τ) (μ := (canonicalMeasure u (w.tests u)).dl)
    (D := (w.tests u).source) hc (inducing_strong r hψ (w.tests u))
    (fun f ↦ ⟨Jets.continuous f.prop.2,f.prop.1⟩)

include r hψ a in
/-- The target rule uses the fixed Haar measure of the ambient
group. Strong continuity follows from the actual section chart. -/
theorem target_density_iff :
    CharacterDensity U.dg (w.tests u).target (sectionAction Y) ↔
      (regular_target (w.tests u) Y).Valid := by
  let τ := sectionAction Y
  let : PolynormableSpace ℂ τ.V := inferInstanceAs (PolynormableSpace ℂ Y.X)
  let : FirstCountableTopology τ.V := inferInstanceAs (FirstCountableTopology Y.X)
  have hc : @CompleteSpace Y.X (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  exact density_iff (π := τ) (μ := U.dg) (D := (w.tests u).target) hc (a.strong r hψ)
    (fun f ↦ ⟨Jets.continuous f.prop.2,f.prop.1⟩)

end BMSZ.Theory.LeviExtension
