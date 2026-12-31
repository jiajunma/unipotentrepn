import CombUnipotent.Theory.GoodIntegralFamilyPoints

/-! # Using separately registered targets and independent support frames -/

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

variable (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

/-- The family of comparison identities is assembled from the
pointwise registrations. Its support frames need only be identified
on a prefix of the same tower. -/
theorem InducedInputs.of_points [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
    [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (z : Covers L)
    (t : RegisteredTargets m u a e) (s : SupportSources m u) : InducedInputs m u := by
  intro h
  obtain ⟨X,hx,d,f,sv,hi⟩ := t.assemble m u a e h
  refine ⟨X,hx,fun ψ hψ ↦ ?_⟩
  let j : {ψ // u.frame.native.Natural ψ} := ⟨ψ,hψ⟩
  obtain ⟨v⟩ := f j
  obtain ⟨X',hx',Y,⟨w⟩,g⟩ := s h ψ hψ
  obtain ⟨q,hq⟩ := Prefix.unique b z hx' hx
  have hb := (g.identify w v q hq).matrix m.Z u
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  exact ⟨d.Y j,⟨v⟩,d.inputs m.Z u (prior_reading (k := k) m a hx e) j sv
    ((comparisons_iff _).mp hi).2 Q.member Q.setup hb⟩

end BMSZ.Theory.GoodIntegral
