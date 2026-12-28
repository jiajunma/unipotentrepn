import CombUnipotent.Theory.WavefrontVector

/-! # All directional orders of the coefficients on the smaller group -/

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

variable {Y : Sections U}

theorem coefficient_order (h : Regular U.native.K.subtype {d | Direction d} Y.τ)
    (hc : ∀ x, Continuous fun g ↦ Y.τ g x) (x : Y.X) (l : Y.X →L[ℂ] ℂ) (n : ℕ) :
    Extension.order {d | Direction d} (fun g ↦ l (Y.τ g x)) n := by
  induction n generalizing x with
  | zero => exact l.continuous.comp (hc x)
  | succ n ih =>
    refine ⟨l.continuous.comp (hc x),fun d hd ↦ ?_⟩
    obtain ⟨b,_,hb⟩ := (h.smooth d hd).differential
    refine ⟨_,ih (b 0 x),fun g ↦ ?_⟩
    simp only [map_mul]
    exact hb 0 x (l.comp (Y.τ g))

end BMSZ.Theory.WavefrontRow
