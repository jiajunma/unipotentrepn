import CombUnipotent.Analysis.SphericalRootsRegular

/-! # Harish-Chandra estimates from the root charts of any of the six types -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {B K M L : Subgroup G} [LocallyCompactSpace B]
    {C : Triangular.Chart B (w o)} {dg : Measure G}

theorem weight (C : Triangular.Chart B (w o)) (D : ANCoordinates B K) (g : G) :
    D.weight g = exp (half R (C.H (D.β g))) := (seed o D C).weight _

theorem spherical (C : Triangular.Chart B (w o)) (D : ANCoordinates B K) (dk : Measure K) (g : G) :
    D.sphericalFunction dk g = ∫ k : K, exp (half R (C.H (D.β (k*g)))) ∂dk := by
  simp only [ANCoordinates.sphericalFunction,weight C]

include C in
theorem Model.lower (A : Model C K z) (D : ANCoordinates B K) [CompactSpace K] (dk : Measure K)
    [IsProbabilityMeasure dk] {t : Coord R.rank} (ht : t ∈ R.chamber) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
      D.sphericalFunction dk (axis C t) :=
  A.adjoint.lower D dk ht

/-- Lie group coordinate input, independent of all Haar normalizations.
The open-cell coverage condition will be imposed separately on the chosen measure.
There is no minor, root-chain integral or spherical estimate in this record. -/
structure Coordinates (R : Signature) (B K M L : Subgroup G) [LocallyCompactSpace B]
    (n z : ℕ) where
  order : Order R n
  chart : Triangular.Chart B (w order)
  D : ANCoordinates B K
  matrix : Model chart K z
  opposite : Opposite chart K M L
  expression : Expression D opposite
  embedding : IsOpenEmbedding (Orbit.coordinate B L.subtype)

namespace Coordinates
variable (P : Coordinates R B K M L n z)

def a := axis P.chart

def FullMeasure (B L : Subgroup G) (dg : Measure G) : Prop :=
  ∀ᵐ g ∂dg, g ∈ Set.range (Orbit.coordinate B L.subtype)

def group (h : FullMeasure B L dg) : GroupData R B K M L dg n z where
  order := P.order
  chart := P.chart
  D := P.D
  matrix := P.matrix
  opposite := P.opposite
  word := ⟨P.expression.word,P.embedding,h⟩

variable [CompactSpace K] [CompactSpace M] [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (h : FullMeasure B L dg) (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

include h in
theorem estimate : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
        P.D.sphericalFunction dk (P.a t) ∧
      P.D.sphericalFunction dk (P.a t) ≤ c * poly P.expression.factors.length t *
        exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  obtain ⟨c,hc,hu⟩ := (P.group h).upper dk
  have he : (P.group h).word.roots.length = P.expression.factors.length := by
    change (letters P.D P.expression.factors).length = _
    rw [letters,List.length_map]
  rw [he] at hu
  exact ⟨c,hc,fun t ht ↦ ⟨P.matrix.lower P.D dk ht,hu t ht⟩⟩

def hc (h : FullMeasure B L dg) {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) :
    HC R.kind.alpha R.kind.beta (R.kind.nu R.dim)
      (P.D.profile (R := R) dk P.a T) := (P.group h).hc dk hT

omit [CompactSpace M] in
theorem profile_eq (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] {T : Set (Coord R.rank)} (t : G → Coord R.rank)
    (ht : ∀ g, t g ∈ T ∧ ∃ k l : K, g = (k : G) * P.a (t g) * (l : G)) (g : G) :
    P.D.profile (R := R) dk P.a T (t g) =
      ∫ k : K, exp (half R (P.chart.H (P.D.β (k*g)))) ∂dk :=
  (P.D.profile_eq dg P.chart.db dk t ht g).trans (spherical P.chart P.D dk g)

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots
