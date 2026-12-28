import CombUnipotent.Theory.GoodIntegralBarStep

/-! # The parabolic comparison for the specified source metric -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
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
  {domain : LiftDomain} (m : GoodParabolic.Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  {X : Smooth (L.obj p.tail)} (h : W.Admits C L domain p.tail X)
  (w : Witness X)

include e hv hc h in
/-- The smooth dual in the principal series may be constructed from
the metric of our choice. The degree and strict margin follow from
the same row, independently of the metric. -/
theorem principal :
    m.Z.family.PrincipalData X.π (Bar.pair w) (L.obj p.tail).cycle := by
  let s := L.labels p
  let t := L.labels p.tail
  have he := GoodDirections.exponentials _ a hv
  have hx := GoodGrowth.regular h.series he
  obtain ⟨_,hp,r⟩ := h.series.verified.1.induction
  have z : ClassicalGroup.Family.CompactSeries m.Z X := by
    exact chart_sections s t hd m.Z a e r (GoodGrowth.series h.series) (m.comparison X h)
  exact z.principal m.Z (p.program s t hd).setup (p.program s t hd).member a
    (preceding s t hd a e r) r w (hc X hx w) he (margins s t hd m.Z.family hp).2

include e hv hc h in
theorem prescribed_principal :
    ∃ v : Witness X, metric v = metric w ∧
      m.Z.family.PrincipalData X.π v.pair (L.obj p.tail).cycle :=
  ⟨Bar.witness w,bar_metric w,principal m a e hv hc h w⟩

end BMSZ.Theory.GoodIntegral
