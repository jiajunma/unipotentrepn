import CombUnipotent.Theory.GoodIntegralFullSigned

/-! # One family comparison without support frames in the direct cases -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open FullBound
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
  (m : GoodParabolic.Base D W b c p hd)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
    (hc : GoodGrowth.CompactTopology (L.obj p.tail))

/-- Schmid--Vilonen and the top dimensional induction law, with
neither an associated-variety estimate nor a matrix registration. -/
def CharacterInputs : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (ι : Type) (d : InducedFamily m.Z u ι),
      (d.parabolic m.Z u (prior_reading (k := k) m a hx e)).SchmidVilonen ∧
      WavefrontEquation (d.parabolic m.Z u (prior_reading (k := k) m a hx e)) ∧
      ∀ ψ, u.frame.native.Natural ψ → ∃ j, Nonempty (VectorSection u ψ X.π (d.Y j))

omit hInducedSupport in
theorem LeviSources.characters (l : LeviSources m u a e) : CharacterInputs m u a e := by
  intro h
  obtain ⟨X,hx,ι,d,reg,v⟩ := l h
  exact ⟨X,hx,ι,d,hSchmidVilonen.out _ reg,
    ((comparisons_iff _).mp (hWavefrontInduction.out _ reg)).2,v⟩

omit hSchmidVilonen hWavefrontInduction in
include hv hc in
set_option maxHeartbeats 1800000 in
theorem CharacterInputs.once
    (l : CharacterInputs m u a e) (z : Covers L)
    (s : (L.obj p).sig.kind = .Cstar → SupportSources m u) : Once m (nativeFactors m u) := by
  intro h
  obtain ⟨X,hx,ι,d,sv,eq,v⟩ := l h
  let P := nativeFactors m u
  refine ⟨X,hx,fun j ↦ ?_⟩
  obtain ⟨n,⟨w⟩⟩ := v (P.ψ j) (P.natural j)
  have ha := prior_reading (k := k) m a hx e
  refine FullBound.signed m.Z u ha D hx.series.theorem_10_9.1 d sv eq n w ?_
  by_cases hn : (L.obj p).sig.kind = .Cstar
  · obtain ⟨V,hV,Y,⟨v⟩,g⟩ := s hn h (P.ψ j) (P.natural j)
    obtain ⟨q,hq⟩ := Prefix.unique b z hV hx
    let Q := p.program (L.labels p) (L.labels p.tail) hd
    have hb := (g.identify v w q hq).matrix m.Z u
    exact FullBound.of_matrix m.Z u Q.setup hb
  exact FullBound.vector m u a e hv hc hx.series hn (P.natural j) w

end BMSZ.Theory.GoodIntegral
