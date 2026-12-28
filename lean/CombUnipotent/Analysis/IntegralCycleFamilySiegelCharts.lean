import CombUnipotent.Analysis.IntegralCycleFamilySiegelScalar

/-! # One comparison of the oscillator family for every source in the induction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Moment.Cycle.Stabilizer.FamilyBounds

variable {A₀ : Stage} {i : Cases s xs}
  {Z : Weak.Diagrams A₀.toClassicalGroup U R s xs q i} {X : Smooth A₀}

namespace SiegelFactors
variable (Z) (P : Z.family.SiegelFactors)

/-- The two geometric section spaces for each fixed inducing character.
Their Fréchet realizations may depend on the source. -/
def Charts (X : Smooth A₀) : Prop :=
  ∀ j, ∃ L Y, ParabolicChart Z X P.k P.chart (P.ψ j) L Y

theorem parabolic (d : P.Decomposition) (h : P.Charts Z X) : ParabolicSeries Z X := by
  choose L Y c using h
  let M := fun j ↦ Classical.choice (c j).scalar
  have hp (j) : ParabolicSections Z X (L j) (Y j) :=
    ⟨P.k,P.chart,P.ψ j,P.natural j,c j⟩
  cases d with
  | direct hs e he ha =>
    obtain ⟨b,hb⟩ := P.direct M e he ha
    exact .direct hs hp b hb
  | residual hs W signs f p hi hf hsurj hk he =>
    obtain ⟨a,b,hin,hleft,honto,hex,hright⟩ :=
      P.residual (M (first s)) W f p hi hf hsurj hk he
    exact .residual hs W signs (hp (first s)) hin hleft honto hex hright

end SiegelFactors

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
