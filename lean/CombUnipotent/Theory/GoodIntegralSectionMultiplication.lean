import CombUnipotent.Theory.GoodIntegralSmoothAction

/-! # An ordinary multiplication chart supplies both infinitesimal tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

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

theorem SectionGeometry.reciprocal (z : SectionGeometry Z X k u ψ L Y) :
    ∃ N : Sections RG, Nonempty (ScalarSection u (Diagonal.Forms.reciprocal ψ) N) := by
  cases z with
  | chart _ _ _ _ L₂ _ hσ₀ _ hr' _ hc₂' _ hs₂ =>
    have := Chart.separated u L₂ hr'
    exact ⟨_,⟨sectionOfValues u _ L₂ _ hσ₀ hr' hc₂' hs₂⟩⟩

variable {P : Z.family.SiegelFactors}
  (m : Multiplication P.chart.frame.native.large RG.native.K.subtype)

include m in
theorem parameter_tests (g : Geometries Z P X) : ParameterTests Z P where
  direct j := induced_first (P.normalized j) m (P.natural j).continuous
  dual _ j := by
    obtain ⟨_,_,z⟩ := g j
    obtain ⟨N,⟨S⟩⟩ := z.reciprocal
    exact ⟨N,⟨S⟩,induced_first S m ((P.natural j).continuous.comp continuous_inv)⟩

include m in
theorem section_charts (g : Geometries Z P X) : P.Charts Z X :=
  (parameter_tests m g).charts g

end Directional

end BMSZ.Theory.GoodIntegral
