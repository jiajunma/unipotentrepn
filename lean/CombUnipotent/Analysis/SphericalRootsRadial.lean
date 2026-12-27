import CombUnipotent.Analysis.SphericalRootsPlane
import CombUnipotent.Analysis.SphericalRootsMeasurable

/-! # Positivity data for an actual source and target signature -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Topology

variable {R s : Signature} {n z : ℕ} {μ : ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K]
  {dg : Measure G} (P : Coordinates R B K M L n z)

include P in
theorem Coordinates.locallyCompact : LocallyCompactSpace G :=
  P.D.split.symm.isClosedEmbedding.locallyCompactSpace

/-- Structural and quantitative hypotheses of the source. Only the source
coefficient majorant occurs here. The spherical function is constructed. -/
structure Radial (P : Coordinates R B K M L n z) (dg : Measure G) (s : Signature)
    (μ : ℝ) where
  full : Coordinates.FullMeasure B L dg
  T : Set (Coord R.rank)
  sub : T ⊆ R.chamber
  c : ℝ
  pos : 0 < c
  cartan : Cartan dg (R.restricted T c)
  factors : ∀ g, cartan.coord g ∈ T ∧
    ∃ k l : K, g = (k : G) * P.a (cartan.coord g) * (l : G)
  dual : R.kind = s.kind.dual
  size : R.kind.nu R.dim ≤ s.dim
  over : R.kind.nu R.dim + R.kind.extra - s.dim < μ
  U : Coord R.rank → ℝ
  growth : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U

namespace Radial
variable {P} (Y : Radial P dg s μ) [dg.IsHaarMeasure]

def profile := P.D.profile (R := R) (probability K) P.a Y.T

theorem coefficient (g : G) : Y.profile (Y.cartan.coord g) =
    P.D.sphericalFunction (probability K) g := by
  have := P.locallyCompact
  have := P.right dg
  exact (P.group Y.full).coefficient (probability K) Y.cartan.coord Y.factors g

variable [CompactSpace M]

def hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Y.profile := by
  have := P.locallyCompact
  have := P.right dg
  exact P.hc (probability K) Y.full Y.sub

def data : Data dg R.kind R.rank R.dim s.dim μ := by
  have := P.locallyCompact
  have := P.right dg
  exact (P.group Y.full).data (probability K) Y.sub Y.pos Y.cartan Y.factors
    ((ActualMargins.parity_extra s R Y.dual).mp Y.size) Y.over
    ((isBounded_iff (Data.mult_pos _).le Y.hc).mpr Y.growth)

theorem identification (g : G) : Y.data.Ξ (Y.data.T.coord g) =
    P.D.sphericalFunction (probability K) g := Y.coefficient g

theorem integral (g : G) : Y.data.Ξ (Y.data.T.coord g) =
    ∫ k : K, Real.exp (half R (P.chart.H (P.D.β (k*g)))) ∂probability K :=
  (Y.identification g).trans (spherical P.chart P.D _ _)

theorem formula : XiFormula (probability K) (fun g ↦ Y.data.Ξ (Y.data.T.coord g)) := by
  have := P.locallyCompact
  have := P.right dg
  rw [funext Y.identification]
  exact (P.group Y.full).formula (probability K)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {π : Action G E} {τ : Action G F}

theorem hls [CompleteSpace E] [CompleteSpace F]
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z) :
    HLS11 dg K π τ Y.data.xi (WeakRegular dg τ) := by
  have := P.locallyCompact
  have := P.inv dg
  exact P.D.hls_data dg P.chart.db (probability K) hπ hτ Y.data Y.identification

theorem weak [CompleteSpace F] (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ F) (hd : Dense (S : Set F))
    (hl : ∀ y : S, Y.data.Last (coeff τ y y)) :
    WeakRegular dg τ := by
  have := P.locallyCompact
  exact ActualExtension.weak_piece Y.dual Y.data (CHH.weak dg hτ) ((P.edge dg).weak hτ) S hd hl

theorem gram_positive [CompleteSpace E] [CompleteSpace F]
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ F) (hd : Dense (S : Set F))
    (hl : ∀ y : S, Y.data.Last (coeff τ y y)) {r : ℕ} (u : Fin r → E) (v : Fin r → F)
    (hf : ∀ i j, Y.data.First (coeff π (u i) (u j)))
    (hk : ∀ i j, Y.data.Last (coeff τ (v i) (v j))) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) := by
  have := P.locallyCompact
  have := P.inv dg
  exact Y.data.hls Y.formula hπ hτ (Y.weak hτ S hd hl) u v hf hk

end Radial
end BMSZ.Analysis.Positive.ClassicalRoots
