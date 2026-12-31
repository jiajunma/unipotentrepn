import CombUnipotent.Theory.WavefrontChainLift

/-! # A single wavefront comparison after the strict predecessor has been constructed -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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

variable {X Y : Smooth (L.obj p.tail)}

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

/-- The antecedent is supplied by the induction on the input partition.
No particular result at the current row is required. -/
def Once : Prop :=
  (∃ X, Prefix W C L p.tail X) → ∃ X, Prefix W C L p.tail X ∧ Agreement m P X

omit hCharacterAction hPrimitive hSchmidVilonen hWavefrontInduction in
theorem Once.of_sections (q : (∃ X, Prefix W C L p.tail X) →
    ∃ X, Prefix W C L p.tail X ∧ ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y) :
    Once m P := by
  intro h
  obtain ⟨X,hX,g⟩ := q h
  exact ⟨X,hX,agreement_of_sections m P hX.series g⟩

omit hCharacterAction hPrimitive hSchmidVilonen hWavefrontInduction in
theorem Once.at_prefix (q : Once m P) (u : Covers L) (hx : Prefix W C L p.tail X) :
    Agreement m P X := by
  obtain ⟨Y,hy,g⟩ := q ⟨X,hx⟩
  exact g.aligned m P u hy hx

include e hv hc ez

theorem Once.advance (q : Once m P) (u : Covers L) (hx : Prefix W C L p.tail X)
    (g : ChartsAt m P X) :
    IntegralStep (L.labels p) (L.labels p.tail) hd m.Z.family (rowLift m X) ∧
      Prefix W C L p (rowLift m X).rep :=
  g.integrals m P a e hv hc z ez (q.at_prefix m P u hx) hx

theorem Once.registered (q : Once m P) (u : Covers L)
    (v : RegisteredPlan (W.bind C D) L) (g : ChartsAt m P (v.plan.rep p.tail)) :
    IntegralStep (L.labels p) (L.labels p.tail) hd m.Z.family (rowLift m (v.plan.rep p.tail)) ∧
      Equivalent (rowLift m (v.plan.rep p.tail)).rep (v.plan.rep p) := by
  obtain ⟨j,hj⟩ := q.advance m P a e hv hc z ez u (Prefix.registered v p.tail) g
  exact ⟨j,Prefix.unique b u hj (Prefix.registered v p)⟩

end BMSZ.Theory.WavefrontRow
