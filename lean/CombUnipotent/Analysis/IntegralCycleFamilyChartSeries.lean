import CombUnipotent.Analysis.IntegralCycleFamilyCompletionSeries
import CombUnipotent.Analysis.IntegralCycleFamilyChartSections

/-! # Both principal series comparisons from the parabolic chart -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i : Cases s xs} (T : FamilyBounds.Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

attribute [local instance] StarExact.full_smul rowUniform conjugateUniform rowGroup

/-- Both branches of Lemma 7.9 with parabolic charts on every principal
series factor. -/
inductive ParabolicSeries (X : Smooth A) : Prop
  | direct
    (hs : s ≠ .Cstar)
    {L : Characters s → Sections RG} {Y : Characters s → Sections UG}
    (p : ∀ j, ParabolicSections T X (L j) (Y j))
    (e : (∀ k, T.family.space k) ≃L[ℂ] (∀ j, (L j).X))
    (he : ∀ g z, e (piAct T.family.action g z) = piAct (fun j a ↦ (L j).τ a) g (e z))
  | residual
    (hC : s = .Cstar)
    (Z : T.family.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    {L : Sections RG} {Y : Sections UG}
    (sectionData : ParabolicSections T X L Y)
    {f : (∀ k, T.family.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct T.family.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))

set_option maxHeartbeats 1200000 in
/-- Deduce the comparison for the compact finite modules from the
preceding row and the parabolic data. -/
theorem ParabolicSeries.compact
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (FamilyBounds.assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (z : ParabolicSeries T X) : CompactSeries T X := by
  cases z with
  | direct hs p e he =>
    exact .direct hs (fun j ↦ (p j).row T hsetup ht a ha r hg) e he
  | residual hC Z signs h hi hf hsurj hk he =>
    exact .residual hC Z signs (h.row T hsetup ht a ha r hg) hi hf hsurj hk he

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
