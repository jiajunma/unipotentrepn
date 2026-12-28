import CombUnipotent.Theory.GoodIntegralSliceBundles
import CombUnipotent.Theory.GoodIntegralVectorSections
import CombUnipotent.Theory.GoodIntegralFixedCells

/-! # The actual common quotient supplies all open-cell section data -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Directional WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

open Analysis.OpenCell Analysis.OpenCell.Compact
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup conjugateGroup

set_option maxHeartbeats 2600000 in
/-- This construction is independent of the wavefront comparison,
Rallis decomposition and terminal classification of the packet. -/
theorem open_cells : OpenCells m u := by
  intro X hX ψ hψ
  obtain ⟨v,hv,⟨hc⟩⟩ := Schwartz.small_chart u
  obtain ⟨h₁,h₂⟩ := scalar_bounds u hψ
  have := Slice.hausdorff u
  obtain ⟨d,C,C',Q,Q',D,D'⟩ := Slice.bundles u hv
    (ψ.comp (smallLift u.frame.native.diagonal)) h₁.1 h₂.1
  exact small_sections m.Z X hX.theorem_10_9.1.complete hψ hv hc
    (Slice.continuous_base u) Q Q' D D'

theorem fixed_cells : FixedCells m u :=
  (open_cells m u).fixed m u

end BMSZ.Theory.GoodIntegral
