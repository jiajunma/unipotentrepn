import CombUnipotent.Theory.JAMSSeriesMeans
import CombUnipotent.Theory.JAMSSeriesBoundary
import CombUnipotent.Theory.JAMSSeriesPath

/-! # Transporting the finite derivative and taking its limit -/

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

theorem series_signed_constant {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (D : ℕ →
    Positive.Form X.V) (hcD : ∀ n, Continuous (fun z : X.V × X.V ↦ D n z.1 z.2)) (hp : ∀ n x,
    Positive.Nonnegative (D n x x)) (P : Positive.Form X.V) (hl : ∀ x, Tendsto (fun n ↦ (levelSum D
    n x x).re) atTop (𝓝 (P x x).re)) (c : ℝ → Unitary cv z) (hc : OpenCell.Compact.Direction c) (A
    : Signature.Sq (cv,z)) (h : WeakFlow (fun t ↦ operators X (c t)) (signedAction X d A)) (hg : ∀
    (S : Set X.V), IsCompact S → ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (x : X.V), x ∈ S →
    |levelSlope D n (signedAction X d A) x| ≤ f n) :
    ∀ (s : ℝ) (x : X.V), (P (X.act (c s) x) (X.act (c s) x)).re = (P x x).re := by
  haveI : PolynormableSpace ℂ X.V := ht.1
  haveI : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  have hu := series_unitary_weak_continuous ht c hc
  exact series_flow_limit (fun t ↦ operators X (c t)) (signedAction X d A) h hu D hp hcD P hl
    (series_interval_decay D (fun t ↦ operators X (c t)) (signedAction X d A) hu hg)

theorem series_signed_estimate {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC : IsCompact C) (B : ℕ →
    Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2) (D : ℕ →
    Positive.Form X.V) (A : Signature.Sq (cv,z)) (ho : ∀ (n : ℕ) (x : X.V), levelSlope D n
    (signedAction X d A) x = (∫ g in C, levelSlope B n (signedAction X d (Signature.projection
    (cv,z) g * A * Signature.projection (cv,z) g⁻¹)) (X.act g x) ∂μ)) (M L : ℝ) (hG : ∀ g ∈ C,
    formSkew (cv,z) (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) ∧ ∀ i j,
    ‖unitaryColumns cv z (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) i j‖
    ≤ M) (hpw : ∀ A : Signature.Sq (cv,z), formSkew (cv,z) A → (∀ i j, ‖unitaryColumns cv z A i j‖
    ≤ M) → ∀ (n : ℕ) (x : X.V), |levelSlope B n (signedAction X d A) x| ≤ L * (((n:ℝ)+1)^2 * ((B n
    x x).re + (B (n+1) x x).re))) :
    ∀ n x, |levelSlope D n (signedAction X d A) x| ≤ L * (((n:ℝ)+1)^2 * (orbitIntegral X μ C (B
      n) x + orbitIntegral X μ C (B (n+1)) x)) := by
  intro n x
  rw [ho n x]
  apply series_orbit_bound μ hC ht.2.2.2.1 B hb (fun g ↦ signedAction X d (Signature.projection (cv, z) g * A * Signature.projection (cv, z) g⁻¹)) n x L
  intro g hg
  exact hpw _ (hG g hg).1 (hG g hg).2 n (X.act g x)

theorem series_signed_integral {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)]
    (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set (Unitary cv z)) (hC :
    IsCompact C) (B : ℕ → Positive.Form X.V) (hb : ∀ n, Continuous fun z : X.V × X.V ↦ B n z.1 z.2)
    (D : ℕ → Positive.Form X.V) (he : ∀ n x y, D n x y = meanPair μ C (operators X) (B n) x y) (A :
    Signature.Sq (cv,z)) (hs : formSkew (cv,z) A) (n : ℕ) (x : X.V) :
    levelSlope D n (signedAction X d A) x = (∫ g in C, levelSlope B n (signedAction X d
      (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹)) (X.act g x) ∂μ) := by
  have h := series_finite_integral μ hC (operators X) ht.2.2.2.1 B hb D he n
  exact series_slope_integral μ hC (operators X) ht.2.2.2.1 B hb D n h (signedAction X d A)
    (fun g ↦ signedAction X d (Signature.projection (cv, z) g * A * Signature.projection (cv, z) g⁻¹))
    (series_conjugate_transport ht hd A hs) x

theorem series_signed_vanishes {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [MeasurableSpace (Unitary cv z)]
    [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)) [IsFiniteMeasureOnCompacts μ] (C : Set
    (Unitary cv z)) (hC : IsCompact C) (B : ℕ → Positive.Form X.V) (hp : ∀ n x,
    Positive.Nonnegative (B n x x)) (hi : CompactRapidDecay (fun n ↦ orbitIntegral X μ C (B n))) (D
    : ℕ → Positive.Form X.V) (A : Signature.Sq (cv,z)) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ n x,
    |levelSlope D n (signedAction X d A) x| ≤ L * (((n:ℝ)+1)^2 * (orbitIntegral X μ C (B n) x +
    orbitIntegral X μ C (B (n+1)) x))) :
    ∀ (S : Set X.V), IsCompact S → ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (x : X.V), x ∈
      S → |levelSlope D n (signedAction X d A) x| ≤ f n := by
  exact series_slope_decay D (signedAction X d A) (fun n ↦ orbitIntegral X μ C (B n))
    (covariant_rapid_nonnegative μ C X B hp) hi L hL hb

end BMSZ.Theory.Paper.JAMS
