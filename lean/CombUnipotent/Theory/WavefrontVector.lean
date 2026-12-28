import CombUnipotent.Theory.WavefrontChartModels

/-! # The normalized vector-valued section on the smaller group -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

variable (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  (π : A.G →* (E →L[ℂ] E))

/-- The scalar on the smaller parabolic in the fixed normalization. -/
def smallCharacter (t : u.frame.native.W.small) : ℂ :=
  targetScalar (ψ.comp (smallLift u.frame.native.diagonal)) t

/-- Weak smoothness and the two transformation laws on the smaller group. -/
structure Normalized (f : U.G → E) : Prop where
  smooth : ∀ (l : E →L[ℂ] ℂ) n, Extension.order {d | Direction d} (fun y ↦ l (f y)) n
  small : ∀ (t : u.frame.native.W.small) y, smallCharacter u ψ t • f (t.val⁻¹ * y) = f y
  middle : ∀ g y, π g (f (u.frame.embedding g⁻¹ * y)) = f y

/-- A realization by all normalized sections, with continuous point evaluations. -/
structure VectorSection (Y : Sections U) where
  ev : U.G → Y.X →L[ℂ] E
  separate : ∀ x y, (∀ t, ev t x = ev t y) → x = y
  right : ∀ g t y, ev t (Y.τ g y) = ev (t*g) y
  normalized : ∀ y, Normalized u ψ π (fun t ↦ ev t y)
  full : ∀ f, Normalized u ψ π f → ∃ y, ∀ t, ev t y = f t

end BMSZ.Theory.WavefrontRow
