import CombUnipotent.Analysis.SphericalLowerWeights

/-!
# The lower Harish-Chandra estimate from the adjoint action

With the convention x = β(x) κ(x), the squared exterior volume of the
image of a nilradical frame by Ad(x⁻¹) acquires the inverse square of
the modular character. Thus its Cartan upper estimate gives a lower
bound for every point of the spherical integral.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Adjoint
open RootDensity Real Matrix MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  {R : Signature} {a : Coord R.rank → G} (A : Adjoint B K R a ι m)
  (D : ANCoordinates B K)

theorem compact (k : K) (U : Matrix ι m ℝ) :
    VolumeFrame.energy (A.rep (k : G)⁻¹ * U) = VolumeFrame.energy U :=
  VolumeFrame.isometry _ (A.orthogonal k⁻¹) _

theorem energy_left (x : G) :
    VolumeFrame.energy (A.rep x⁻¹ * A.frame) =
      |(A.block (D.β x)⁻¹).det|^2 * VolumeFrame.energy A.frame := by
  have h : x⁻¹ = (D.κ x : G)⁻¹ * ((D.β x)⁻¹ : B) := by
    rw [Subgroup.coe_inv, ← _root_.mul_inv_rev, D.reconstruct]
  rw [h, map_mul, Matrix.mul_assoc, A.compact, A.stable, VolumeFrame.change]

theorem energy_right (k : K) {t : Coord R.rank} (ht : t ∈ R.chamber) :
    VolumeFrame.energy (A.rep ((k : G) * a t)⁻¹ * A.frame) ≤
      exp (2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)^2 *
        VolumeFrame.energy A.frame := by
  rw [_root_.mul_inv_rev, map_mul, Matrix.mul_assoc]
  exact (A.energy_bound _ ht).trans_eq (by rw [A.compact])

theorem reciprocal (x : G) :
    |(A.block (D.β x)⁻¹).det| * D.weight x ^ 2 = 1 := by
  rw [A.modulus, D.weight_sq, ← NNReal.coe_mul, ← map_mul, inv_mul_cancel,
    map_one, NNReal.coe_one]

include A in
/-- The bound holds pointwise before averaging, including all walls. -/
theorem weight_lower (k : K) {t : Coord R.rank} (ht : t ∈ R.chamber) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤ D.weight (k*a t) := by
  have h := A.energy_right k ht
  rw [A.energy_left D] at h
  have he := (le_of_mul_le_mul_right h (VolumeFrame.ortho _ A.unit))
  have hs := (sq_le_sq₀ (abs_nonneg _) (exp_pos _).le).mp he
  have hw := mul_le_mul_of_nonneg_right hs (sq_nonneg (D.weight (k*a t)))
  rw [A.reciprocal D] at hw
  apply (sq_le_sq₀ (exp_pos _).le (D.weight_pos _).le).mp
  rw [exp_neg, inv_pow, ← one_div, div_le_iff₀ (by positivity), mul_comm,
    ← exp_natCast_mul, Nat.cast_ofNat]
  exact hw

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk]

include A in
theorem lower {t : Coord R.rank} (ht : t ∈ R.chamber) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤ D.sphericalFunction dk (a t) := by
  let b := exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)
  have hb : (∫ _ : K, b ∂dk) = b := by simp
  refine hb.symm.trans_le ?_
  have hc : Continuous D.weight := by
    let : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    exact ((ANCoordinates.modular_continuous (Measure.haar (G := B))).comp D.cont_β).sqrt
  have hi : Integrable (fun k : K ↦ D.weight (k*a t)) dk :=
    (hc.comp (continuous_subtypeVal.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_mono (integrable_const b) hi (fun k ↦ A.weight_lower D k ht)

end BMSZ.Analysis.Positive.Adjoint
