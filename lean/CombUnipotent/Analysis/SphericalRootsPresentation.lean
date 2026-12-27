import CombUnipotent.Analysis.SphericalRootsParabolic

/-! # Six-family spherical and positivity interface before global factorization -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory

variable {R s : Signature} {n z : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] {B K : Subgroup G} [CompactSpace K]

/-- The input on the group is triangular multiplication, a compact/axis model,
a representative of opposition with its root product and a dense parabolic
double coset. No global product map or measure is part of the input. -/
structure Presentation (R : Signature) (B K : Subgroup G) [CompactSpace K] (n z : ℕ) where
  order : Order R n
  chart : Triangular.Chart B (w order)
  matrix : Model chart K z
  u : K
  reverse : Reverses chart u
  normal : compactPart chart K ≤ Subgroup.normalizer (B : Set G)
  word : RawWord (Weyl.canonical u reverse normal).data
  big : Dense (bigCell chart u)

namespace Presentation
variable (P : Presentation R B K n z)

def opp := Weyl.canonical P.u P.reverse P.normal

theorem dense : Dense (cell B P.opp.L) := P.reverse.dense P.normal P.word P.big

def iwasawa : ANCoordinates B K := P.word.iwasawa P.dense

include P in
theorem localG : LocallyCompactSpace G := by
  have := P.chart.local_B
  exact P.iwasawa.split.symm.isClosedEmbedding.locallyCompactSpace

variable [MeasurableSpace G] [BorelSpace G]

def atlas : letI := P.chart.local_B
    Charts R B K (compactPart P.chart K) P.opp.L n z := by
  have := P.chart.local_B
  exact ⟨P.order,P.chart,P.iwasawa,P.matrix,P.opp.data,P.word.expression P.iwasawa,P.dense⟩

def spherical (g : G) := letI := P.chart.local_B; P.iwasawa.sphericalFunction (probability K) g

theorem integral (g : G) : P.spherical g =
    ∫ k : K, Real.exp (half R (P.chart.H (P.iwasawa.β (k*g)))) ∂probability K := by
  have := P.chart.local_B
  exact ClassicalRoots.spherical P.chart P.iwasawa _ _

theorem estimate : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
    Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
        P.spherical (axis P.chart t) ∧
      P.spherical (axis P.chart t) ≤ c * poly P.word.factors.length t *
        Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have := P.chart.local_B
  exact P.atlas.estimate

def profile := letI := P.chart.local_B; P.iwasawa.profile (R := R) (probability K) (axis P.chart) R.chamber

def hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) P.profile := by
  have := P.chart.local_B
  exact P.atlas.hc

theorem identify (t : G → Coord R.rank)
    (ht : ∀ g, t g ∈ R.chamber ∧ ∃ k l : K, g = (k : G) * axis P.chart (t g) * (l : G))
    (g : G) : P.profile (t g) = P.spherical g := by
  have := P.chart.local_B
  exact P.atlas.identify t ht g

theorem formula : XiFormula (probability K) P.spherical := by
  have := P.chart.local_B
  have := P.localG
  have := P.atlas.root.right P.atlas.dg
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact P.iwasawa.formula P.atlas.dg P.chart.db (probability K)

def radial {μ : ℝ} {dg : Measure G} [dg.IsHaarMeasure] {T : Set (Coord R.rank)}
    (hT : T ⊆ R.chamber) {c : ℝ} (hc : 0 < c) (cartan : Cartan dg (R.restricted T c))
    (ht : ∀ g, cartan.coord g ∈ T ∧ ∃ k l : K, g = (k : G) * axis P.chart (cartan.coord g) * (l : G))
    (hdual : R.kind = s.kind.dual) (hsize : R.kind.nu R.dim ≤ s.dim)
    (hover : R.kind.nu R.dim + R.kind.extra - s.dim < μ) {U : Coord R.rank → ℝ}
    (hU : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U) :
    letI := P.chart.local_B
    Radial P.atlas.root dg s μ := by
  have := P.chart.local_B
  exact P.atlas.radial hT hc cartan ht hdual hsize hover hU

end Presentation
end BMSZ.Analysis.Positive.ClassicalRoots
