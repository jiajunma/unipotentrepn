import CombUnipotent.Analysis.SphericalUpperStructure
import CombUnipotent.Analysis.SphericalVectorPositive

/-!
# Interfaces to the radial estimates and to Lemma 6.16

Both the source density and the Harish-Chandra record are constructed
from the same signature. Compact factorization identifies the radial
profile at group coordinates with the actual spherical coefficient.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open Real MeasureTheory RootDensity Matrix

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {R : Signature} {a : Coord R.rank → G}
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  {A : Adjoint B K R a ι m}

namespace Adjoint

theorem reflected (A : Adjoint B K R a ι m) :
    AdjointTable R (fun t i ↦ -A.wt t i) := by
  intro t f hf
  have h := A.table t (fun x ↦ f (-x)) (by simpa using hf)
  simpa only [neg_neg, mul_comm] using h

theorem forward (A : Adjoint B K R a ι m) (U : Matrix ι m ℝ) {t : Coord R.rank}
    (ht : t ∈ R.chamber) :
    VolumeFrame.energy (A.rep (a t) * U) ≤
      exp (2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)^2 * VolumeFrame.energy U := by
  have h := expansion_prod A.reflected ht
  simp only [neg_neg] at h
  rw [A.cartan, ← h]
  exact VolumeFrame.diagonal_bound _ (fun i ↦ (exp_pos _).le) _

/-- The opposite pointwise inequality. For x=ka this time use
β(x)=xκ(x)⁻¹, eliminating the inverse Cartan element. -/
theorem weight_upper (A : Adjoint B K R a ι m) (D : ANCoordinates B K) (k : K)
    {t : Coord R.rank} (ht : t ∈ R.chamber) :
    D.weight (k*a t) ≤ exp (rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  let x := (k : G) * a t
  have h : (D.β x : G) = (k : G) * a t * (D.κ x : G)⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr (D.reconstruct x).symm]
  have hu := VolumeFrame.ortho _ A.unit
  have he : VolumeFrame.energy (A.rep (D.β x) * A.frame) ≤
      exp (2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)^2 *
        VolumeFrame.energy A.frame := by
    rw [h, map_mul, map_mul, Matrix.mul_assoc, Matrix.mul_assoc, VolumeFrame.isometry _
      (A.orthogonal k)]
    exact (A.forward _ ht).trans_eq (by rw [A.compact])
  rw [A.stable, VolumeFrame.change, A.modulus, ← D.weight_sq] at he
  have hw := (sq_le_sq₀ (sq_nonneg _) (exp_pos _).le).mp (le_of_mul_le_mul_right he hu)
  rw [two_mul, exp_add, ← sq] at hw
  exact (sq_le_sq₀ (D.weight_pos _).le (exp_pos _).le).mp hw

end Adjoint

namespace Bruhat.Cell

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dg : Measure G} {db : Measure B}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  (Z : Cell D A E dg db) (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

/-- Direct target data for all six types on the closed chamber. -/
def target : HC (R.kind.mult / 2) (R.kind.mult ^ 2) (R.kind.nu R.dim)
    (D.profile (R := R) dk a R.chamber) :=
  Z.hc dk (Set.Subset.refl R.chamber)

/-- Direct source data for the single and double integrals with the raw
positive-root product on a measurable subchamber. -/
def source {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {C μ : ℝ} (hC : 0 < C)
    {U : Coord R.rank → ℝ} (hu : ∀ t, 0 ≤ U t)
    (hb : IsBounded R.kind.mult μ (D.profile (R := R) dk a T) U) :
    Input R.kind.mult (R.kind.mult ^ 2) (R.kind.nu R.dim) μ
      (D.profile (R := R) dk a T) (R.restricted T C) U :=
  R.input hT hC (Z.hc dk hT) hu hb

/-- A bound given in ordinary exponential coordinates also suffices. -/
def source_exp {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {C μ : ℝ} (hC : 0 < C)
    {U : Coord R.rank → ℝ} (hu : ∀ t, 0 ≤ U t)
    (hb : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U) :
    Input R.kind.mult (R.kind.mult ^ 2) (R.kind.nu R.dim) μ
      (D.profile (R := R) dk a T) (R.restricted T C) U :=
  Z.source dk hT hC hu ((isBounded_iff (Data.mult_pos _).le (Z.hc dk hT)).mpr hb)

end Bruhat.Cell

namespace ANCoordinates
variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (D : ANCoordinates B K) (dg : Measure G) (db : Measure B)
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

include dg db in
theorem profile_eq {T : Set (Coord R.rank)} (t : G → Coord R.rank)
    (h : ∀ g, t g ∈ T ∧ ∃ k l : K, g = (k : G) * a (t g) * (l : G)) :
    ∀ g, D.profile (R := R) dk a T (t g) = D.sphericalFunction dk g := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact D.profile_coord dk (D.formula dg db dk) t h

end ANCoordinates

namespace Bruhat.Cell
variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dg : Measure G} {db : Measure B}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  (Z : Cell D A E dg db) (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

/-- The radial function is measurable on G even when the coordinates
themselves are supplied only through the Cartan integral identity. -/
def data {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {C μ : ℝ} (hC : 0 < C)
    (t : Cartan dg (R.restricted T C))
    (ht : ∀ g, t.coord g ∈ T ∧ ∃ k l : K, g = (k : G) * a (t.coord g) * (l : G))
    {N : ℕ} (hN : R.kind.nu R.dim + R.kind.extra ≤ N)
    (hμ : R.kind.nu R.dim + R.kind.extra - N < μ) {U : Coord R.rank → ℝ}
    (hb : IsBounded R.kind.mult μ (D.profile (R := R) dk a T) U) :
    Data dg R.kind R.rank R.dim N μ where
  rank := R.rank_bound
  size := hN
  over := hμ
  Ξ := D.profile (R := R) dk a T
  U := U
  J := R.restricted T C
  T := t
  Y := R.restrictedDensity hT hC
  H := Z.hc dk hT
  bounded := hb
  measurable := by
    have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
    have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
    simp_rw [D.profile_eq dg db dk t.coord ht]
    exact (D.formula dg db dk).cont.ofReal.measurable

/-- Lemma 6.16 for this precise instance of the radial data. -/
theorem data_hls [LocallyCompactSpace G] [dg.IsInvInvariant]
    {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) {C μ : ℝ} (hC : 0 < C)
    (t : Cartan dg (R.restricted T C))
    (ht : ∀ g, t.coord g ∈ T ∧ ∃ k l : K, g = (k : G) * a (t.coord g) * (l : G))
    {N : ℕ} (hN : R.kind.nu R.dim + R.kind.extra ≤ N)
    (hμ : R.kind.nu R.dim + R.kind.extra - N < μ) {U : Coord R.rank → ℝ}
    (hb : IsBounded R.kind.mult μ (D.profile (R := R) dk a T) U)
    {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [InnerProductSpace ℂ P] [InnerProductSpace ℂ Q] [CompleteSpace P] [CompleteSpace Q]
    {σ : Action G P} {τ : Action G Q}
    (hσ : ∀ z, Continuous fun g ↦ σ g z) (hτ : ∀ z, Continuous fun g ↦ τ g z) :
    HLS11 dg K σ τ (Z.data dk hT hC t ht hN hμ hb).xi (WeakRegular dg τ) :=
  D.hls_data dg db dk hσ hτ _ (D.profile_eq dg db dk t.coord ht)

end Bruhat.Cell
end BMSZ.Analysis.Positive
