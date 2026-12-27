import CombUnipotent.Analysis.SphericalVectorIwasawa
import CombUnipotent.Analysis.WeakPositive

/-!
# Lemma 6.16 for the Iwasawa spherical function

This application of the regular approximation criterion has no spherical
function identities among its hypotheses.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.ANCoordinates
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {B K : Subgroup G} [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (D : ANCoordinates B K) (dg : Measure G) [dg.IsHaarMeasure] [dg.IsInvInvariant]
  (db : Measure B) [db.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk]
  {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q]
  [InnerProductSpace ℂ P] [InnerProductSpace ℂ Q] [CompleteSpace P] [CompleteSpace Q]
  {π : Action G P} {τ : Action G Q}
  (hπ : ∀ z, Continuous fun g ↦ π g z)
  (hτ : ∀ z, Continuous fun g ↦ τ g z)

include db hπ hτ

theorem hls :
    HLS11 dg K π τ (fun g ↦ (D.sphericalFunction dk g : ℂ)) (WeakRegular dg τ) := by
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (D.formula dg db dk).hls hπ hτ

theorem hls_data {s : Kind} {n d N : ℕ} {μ : ℝ} (A : Data dg s n d N μ)
    (he : ∀ g, A.Ξ (A.T.coord g) = D.sphericalFunction dk g) :
    HLS11 dg K π τ A.xi (WeakRegular dg τ) := by
  have hx : A.xi = fun g ↦ (D.sphericalFunction dk g : ℂ) :=
    funext fun g ↦ congrArg Complex.ofReal (he g)
  rw [hx]
  exact D.hls dg db dk hπ hτ

end BMSZ.Analysis.Positive.ANCoordinates
