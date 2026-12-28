import CombUnipotent.Theory.GoodIntegralFullSmall
import CombUnipotent.Theory.GoodIntegralCompactParameters
import CombUnipotent.Analysis.OpenCellRallisDirect

/-! # Control for all natural characters in the direct cases -/

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace FullBound
open Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}
open Analysis.SectionTen.Moment Orbit Orbit.MYD Analysis.Symplectic Analysis.Heisenberg
attribute [local instance] conjugateGroup

variable (P : Z.family.SiegelFactors)

theorem split_image (d : P.Decomposition) (hn : s ≠ .Cstar) (j : Characters s) :
    SplitImage Z.family (P.series j) := by
  cases d with
  | direct _ e h he =>
    obtain ⟨f,hf⟩ := P.direct P.normalized e h he
    exact coordinate _ (B := P.series) f hf j
  | residual hs => exact False.elim (hn hs)

set_option maxHeartbeats 1600000 in
/-- Both extensions in the even and odd orthogonal cases are covered.
The source filtration and cycle refer to the preceding representation. -/
theorem natural
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (b : Witness X) (htop : Bar.Sobolev b) (hexp : Bar.Exponentials A)
    (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < A.order)
    (hu : Layers.Admits A.dk A.native.K.subtype X.π)
    (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) X.π A.cycle)
    (d : P.Decomposition) (hn : s ≠ .Cstar)
    {χ : P.chart.frame.native.large →* ℂ} (hχ : P.chart.frame.native.Natural χ)
    (g : SmallSections Z X P.chart χ Y) :
    Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ := by
  obtain ⟨j,rfl,_⟩ := SiegelCharacter.complete P hχ
  have hy := image hsetup ht a ha r b htop hexp hg hβ (P.natural j) (P.normalized j) g
  exact of_split Z a hsetup hu hw (split_image P d hn j) hy

end FullBound

end BMSZ.Theory.GoodIntegral
