import CombUnipotent.Theory.TypeAPacketLeviOnto
import CombUnipotent.Theory.TypeAPacketMatch

/-! # Normalized induction in the two unitary rows of Table 2.1 -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Covariant.Signature GoodUnitary InducedUnitary MeasureTheory
open UnitaryLift

namespace Witt
variable {b : DualPart} {pq rs : Signs} {cv : Bool}
  {G H ι : Type} [Group G] [Group H]

/-- One fixed parabolic and one distinguished complex linear factor.
The variable factor and the induced spaces are smooth actions. -/
structure Smooth (b : DualPart) (e : G ≃* group (cv,pq)) (f : H ≃* group (cv,rs))
    (Y : ι → Action H) (Z : ι → Action G) where
  chart : Chart b pq rs
  onto : Function.Surjective (chart.linear.prod chart.residual)
  linear : Action (GLc b)
  fromTrivial : FromTrivial (parabolic b) linear
  [space : TopologicalSpace G]
  K : Subgroup G
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  split : Decomposition (chart.lifted e) dk
  sections : ∀ v, Sections split (tensor linear (Y v)) (Z v)
  block : ∀ v, (sections v).levi = chart.levi e f
  dense : ∀ v, DenseRange (fun x ↦ (sections v).realize x 1)

namespace Smooth
variable {e : G ≃* group (cv,pq)} {f : H ≃* group (cv,rs)}
  {Y : ι → Action H} {Z : ι → Action G} (S : Smooth b e f Y Z)

theorem levi_onto (v : ι) :
    let _ := S.space
    let _ := S.meas
    Function.Surjective (S.sections v).levi := by
  let := S.space
  let := S.meas
  dsimp only
  rw [S.block v]
  exact S.chart.onto e f S.onto

include S in
theorem genuine (v : ι) (hv : (unitary f).Genuine (Y v)) : (unitary e).Genuine (Z v) := by
  let := S.space
  let := S.meas
  exact S.chart.genuine e f (S.sections v) (S.block v) hv

theorem normalized (v : ι) : Normalized S.linear (Y v) (Z v) := by
  let := S.space
  let := S.compact
  let := S.meas
  let := S.opens
  let := S.finite
  let := S.support
  exact (S.sections v).normalized (S.dense v)

theorem matched {X : Action G} (v : ι) (m : Action.Match X (Z v)) :
    Normalized S.linear (Y v) X := (S.normalized v).pull m

include S in
theorem form (v : ι) (hy : Unitarizable (Y v)) (hs : (Z v).Simple) :
    Unitarizable (Z v) :=
  (S.normalized v).unitarizable (gl_unitary S.fromTrivial) hy hs

end Smooth
end Witt

end BMSZ.Theory.TypeAPacket
