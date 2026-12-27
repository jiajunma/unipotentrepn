import CombUnipotent.Analysis.SphericalRootsCell

/-! # Six-type spherical estimates from one collection of root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure

variable {R : Signature} {n z : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]
  {dg : Measure G}

/-- Coordinates and algebraic input. The only condition on the given group
measure in these fields is that the open cell be conull. -/
structure GroupData (R : Signature) (B K M L : Subgroup G) [LocallyCompactSpace B]
    (dg : Measure G) (n z : ℕ) where
  order : Order R n
  chart : Triangular.Chart B (w order)
  D : ANCoordinates B K
  matrix : Model chart K z
  opposite : Opposite chart K M L
  word : OpenCoordinates D opposite dg

def probability (M : Subgroup G) [CompactSpace M] : Measure M :=
  haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance : (probability M).IsHaarMeasure := by unfold probability; infer_instance
instance : IsProbabilityMeasure (probability M) where measure_univ := haarMeasure_self

namespace GroupData
variable (P : GroupData R B K M L dg n z) (dk : Measure K)
  [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

def a := axis P.chart

def profile (T : Set (Coord R.rank)) := P.D.profile (R := R) dk P.a T

omit [CompactSpace M] [dk.IsHaarMeasure] in
theorem lower {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) (t : Coord R.rank) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤ P.profile dk T t :=
  P.matrix.adjoint.profile_lower P.D dk hT t

variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

def cell := P.word.cell P.matrix (probability M)

theorem upper : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
    P.D.sphericalFunction dk (P.a t) ≤
      c * poly P.word.roots.length t * exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) :=
  P.cell.upper dk

def hc {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) :
    HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) (P.profile dk T) :=
  P.cell.hc dk hT

omit [CompactSpace M] in
theorem formula : XiFormula dk (P.D.sphericalFunction dk) := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact P.D.formula dg P.chart.db dk

omit [CompactSpace M] in
theorem coefficient {T : Set (Coord R.rank)} (t : G → Coord R.rank)
    (h : ∀ g, t g ∈ T ∧ ∃ k l : K, g = (k : G) * P.a (t g) * (l : G)) (g : G) :
    P.profile dk T (t g) = P.D.sphericalFunction dk g :=
  P.D.profile_coord dk (P.formula dk) t h g

def source {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {c μ : ℝ} (hc : 0 < c)
    {U : Coord R.rank → ℝ} (hu : ∀ t, 0 ≤ U t)
    (hb : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U) :
    Input R.kind.mult (R.kind.mult ^ 2) (R.kind.nu R.dim) μ
      (P.profile dk T) (R.restricted T c) U :=
  P.cell.source_exp dk hT hc hu hb

def data {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {c μ : ℝ} (hc : 0 < c)
    (t : Cartan dg (R.restricted T c))
    (ht : ∀ g, t.coord g ∈ T ∧ ∃ k l : K, g = (k : G) * P.a (t.coord g) * (l : G))
    {N : ℕ} (hN : R.kind.nu R.dim + R.kind.extra ≤ N)
    (hμ : R.kind.nu R.dim + R.kind.extra - N < μ) {U : Coord R.rank → ℝ}
    (hb : IsBounded R.kind.mult μ (P.profile dk T) U) :
    Data dg R.kind R.rank R.dim N μ :=
  P.cell.data dk hT hc t ht hN hμ hb

end GroupData
end BMSZ.Analysis.Positive.ClassicalRoots
