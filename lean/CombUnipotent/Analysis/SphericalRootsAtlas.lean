import CombUnipotent.Analysis.SphericalRootsEmbedding

/-! # Entry points without a measure, an orbit embedding or spherical estimates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory

variable {R s : Signature} {n z : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]

/-- The density field is purely topological. -/
structure Charts (R : Signature) (B K M L : Subgroup G) [LocallyCompactSpace B]
    (n z : ℕ) where
  order : Order R n
  chart : Triangular.Chart B (w order)
  D : ANCoordinates B K
  matrix : Model chart K z
  opposite : Opposite chart K M L
  expression : Expression D opposite
  dense : Dense (cell B L)

namespace Charts
variable (F : Charts R B K M L n z)

def root : Coordinates R B K M L n z where
  order := F.order
  chart := F.chart
  D := F.D
  matrix := F.matrix
  opposite := F.opposite
  expression := F.expression
  embedding := F.expression.open_embedding F.matrix F.dense

include F in
theorem full (dg : Measure G) [dg.IsHaarMeasure] : Coordinates.FullMeasure B L dg :=
  F.root.full_of_dense dg F.dense

def dg : Measure G := by
  have := F.root.locallyCompact
  exact Measure.haar

instance : F.dg.IsHaarMeasure := by
  have := F.root.locallyCompact
  unfold dg
  infer_instance

def hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) F.root.profile :=
  F.root.target (F.full F.dg)

theorem estimate : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
    Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
        F.D.sphericalFunction (probability K) (axis F.chart t) ∧
      F.D.sphericalFunction (probability K) (axis F.chart t) ≤ c * poly F.expression.factors.length t *
        Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have := F.root.locallyCompact
  have := F.root.right F.dg
  exact F.root.estimate (F.full F.dg) (probability K)

theorem identify (t : G → Coord R.rank)
    (ht : ∀ g, t g ∈ R.chamber ∧ ∃ k l : K, g = (k : G) * axis F.chart (t g) * (l : G))
    (g : G) : F.root.profile (t g) = F.D.sphericalFunction (probability K) g :=
  F.root.identify (dg := F.dg) t ht g

/-- Source for the weak containment, Gram, unitary quotient and growth-step
theorems, for an arbitrary normalization of the source Haar measure. -/
def radial {μ : ℝ} {dg : Measure G} [dg.IsHaarMeasure] {T : Set (Coord R.rank)}
    (hT : T ⊆ R.chamber) {c : ℝ} (hc : 0 < c) (cartan : Cartan dg (R.restricted T c))
    (ht : ∀ g, cartan.coord g ∈ T ∧ ∃ k l : K, g = (k : G) * axis F.chart (cartan.coord g) * (l : G))
    (hdual : R.kind = s.kind.dual) (hsize : R.kind.nu R.dim ≤ s.dim)
    (hover : R.kind.nu R.dim + R.kind.extra - s.dim < μ) {U : Coord R.rank → ℝ}
    (hU : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U) :
    Radial F.root dg s μ :=
  ⟨F.full dg,T,hT,c,hc,cartan,ht,hdual,hsize,hover,U,hU⟩

end Charts
end BMSZ.Analysis.Positive.ClassicalRoots
