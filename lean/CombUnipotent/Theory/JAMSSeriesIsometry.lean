import CombUnipotent.Theory.JAMSSeriesGroup
import CombUnipotent.Theory.JAMSSeriesIntegral

/-! # Invariance, diagonal integrals and definiteness on the given action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_average_invariance {G : Type} [Group G] {X : Action G} {K : Type} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [μ.IsMulRightInvariant] (i : K →* G) {B : Positive.Form X.V} (D
    : Positive.Form X.V) (he : ∀ x y, D x y = meanPair μ Set.univ ((operators X).comp i) B x y) :
    ∀ k x y, D (X.act (i k) x) (X.act (i k) y) = D x y := by
  intro k x y
  rw [he, he]
  exact series_average_right μ ((operators X).comp i) (B := B) k x y

theorem series_from_polar {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {B : Positive.Form
    X.V} (hf : FixedOnLines X B) (hk : ∀ (k : ↥(compactPart (cv,z))) x y, B (X.act (includeCompact
    (cv,z) k) x) (X.act (includeCompact (cv,z) k) y) = B x y) :
    ∀ (g : Unitary cv z) x y, B (X.act g x) (X.act g y) = B x y := by
  intro g x y
  obtain ⟨c, k, hc, he⟩ := series_polar_representative g
  refine series_product_pair g (c (-1/2)) (hf c hc (-1/2)) ?_ x y
  rw [he]
  exact hk k

theorem series_mean_diagonal {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) {X : Action G} (ho : ∀ x, Continuous fun g ↦ X.act g x) {B : Positive.Form X.V}
    (hc : Continuous fun p : X.V × X.V ↦ B p.1 p.2) (x : X.V) :
    (meanPair μ C (operators X) B x x).re = orbitIntegral X μ C B x := by
  exact orbit_real_part μ C (operators X) x (orbit_integrand μ hC (operators X) ho hc x x)

theorem series_unitary_simple {G : Type} [Group G] {X : Action G} {B : Positive.Form X.V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (hc : Continuous fun p : X.V × X.V ↦ B p.1 p.2) (hx : ∃ x, 0 <
    (B x x).re) (hs : X.Simple) (hf : ∀ (g : G) x y, B (X.act g x) (X.act g y) = B x y) :
    UnitaryLift.Unitarizable X := by
  exact series_definite_unitary hp hc hf (series_positive_simple hp hx hs
    (series_kernel_closed hp hc) (series_kernel_stable hp hf))

end BMSZ.Theory.Paper.JAMS
