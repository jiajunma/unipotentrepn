import CombUnipotent.Theory.WavefrontVectorOrder
import CombUnipotent.Theory.GoodIntegralProduct

/-! # Normalized sections are smooth in the actual quotient charts -/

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

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : A.G →* (E →L[ℂ] E)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Normalized.chart {f : U.G → E} (h : Normalized u ψ π f) (l : E →L[ℂ] ℂ)
    {x : V → U.G} (hx : Continuous x)
    (hd : ContDiff ℝ ∞ (graph (NativeCoordinates.action u.second.e) ∘ x)) :
    ContDiff ℝ ∞ (fun z ↦ l (f (x z))) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  obtain ⟨z,hz,⟨m⟩⟩ := p.forms.target_chart p.space hj p.form p.diagonal a.image
    u.C₃.cont F.cont (u.C₂.finite (F.phase k).target)
  obtain ⟨_,h0,hv,he⟩ := m.retract u.C₂.cont hz.continuous hz.zero (word_regular u.C₂.cont hz)
  rw [contDiff_infty]
  exact fun n ↦ hz.regularity h0 hv he hx hd.fst hd.snd (h.smooth l n)

end BMSZ.Theory.WavefrontRow
