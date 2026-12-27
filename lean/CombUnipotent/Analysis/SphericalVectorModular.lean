import CombUnipotent.Analysis.SphericalVectorHaar

/-!
# The modular weight and the cocycle

We derive continuity of the modular character by a single compact test.
The square root is fixed by the convention that right translation of left
Haar measure multiplies the integral by the modular character.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.ANCoordinates
open MeasureTheory MeasureTheory.Measure Real

section
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (dh : Measure H) [dh.IsHaarMeasure]

theorem shifted (u : H → ℝ) (hu : Continuous u) (hs : HasCompactSupport u) (b : H) :
    (∫ y, u (y*b) ∂dh) = (modularCharacter b : ℝ) * ∫ y, u y ∂dh := by
  change _ = (modularCharacterFun b : ℝ) * _
  rw [← integral_map (measurable_mul_const b).aemeasurable hu.aestronglyMeasurable,
    integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport _ dh hu hs,
    modularCharacterFun_eq_haarScalarFactor dh, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]

theorem shift_continuous (u : H → ℝ) (hu : Continuous u) (hs : HasCompactSupport u) :
    Continuous (fun b ↦ ∫ y, u (y*b) ∂dh) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  obtain ⟨V, hV, hb⟩ := exists_compact_mem_nhds b
  refine ContinuousOn.continuousAt (s := V) ?_ hb
  apply continuousOn_integral_of_compact_support (f := fun x y ↦ u (y*x))
    (((show IsCompact (tsupport u) from hs).prod hV).image
      (show Continuous fun z : H × H ↦ z.1 * z.2⁻¹ from continuous_fst.mul continuous_snd.inv))
  · exact (hu.comp (continuous_snd.mul continuous_fst)).continuousOn
  intro x y hx hy
  by_contra h
  exact hy ⟨(y*x,x), ⟨subset_closure h, hx⟩, mul_inv_cancel_right y x⟩

include dh in
theorem modular_continuous : Continuous (fun b : H ↦ (modularCharacter b : ℝ)) := by
  obtain ⟨u, hs, hp, h₁⟩ := exists_continuous_nonneg_pos (1 : H)
  have h : 0 < ∫ y, u y ∂dh :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hp h₁
  have hc := (shift_continuous dh u u.continuous hs).div_const (∫ y, u y ∂dh)
  simpa only [shifted dh u u.continuous hs, mul_div_cancel_right₀ _ h.ne'] using hc

end

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} (D : ANCoordinates B K)

theorem left_β (b : B) (x : G) : D.β (b*x) = b * D.β x := by
  have h : ((b * D.β x : B) : G) * (D.κ x : G) = b*x := by
    rw [Subgroup.coe_mul, mul_assoc, D.reconstruct]
  exact (congrArg D.β h.symm).trans (D.read_β _ _)

theorem left_κ (b : B) (x : G) : D.κ (b*x) = D.κ x := by
  have h : ((b * D.β x : B) : G) * (D.κ x : G) = b*x := by
    rw [Subgroup.coe_mul, mul_assoc, D.reconstruct]
  exact (congrArg D.κ h.symm).trans (D.read_κ _ _)

theorem β_mul (x y : G) : D.β (x*y) = D.β x * D.β ((D.κ x : G)*y) := by
  rw [← D.left_β, ← mul_assoc, D.reconstruct]

theorem κ_mul (x y : G) : D.κ (x*y) = D.κ ((D.κ x : G)*y) := by
  rw [← D.left_κ (D.β x) ((D.κ x : G)*y), ← mul_assoc, D.reconstruct]

variable [IsTopologicalGroup G] [LocallyCompactSpace B]

def weight (x : G) := √(modularCharacter (D.β x) : ℝ)

theorem weight_pos (x : G) : 0 < D.weight x :=
  sqrt_pos.mpr (modularCharacterFun_pos (D.β x))

theorem weight_sq (x : G) : D.weight x ^ 2 = (modularCharacter (D.β x) : ℝ) :=
  sq_sqrt (modularCharacter _).coe_nonneg

theorem weight_mul (x y : G) : D.weight (x*y) = D.weight x * D.weight ((D.κ x : G)*y) := by
  unfold weight
  rw [D.β_mul, map_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]

theorem weight_K (k : K) : D.weight k = 1 := by
  have h : D.β k = 1 := by simpa using D.read_β 1 k
  rw [weight, h, map_one, NNReal.coe_one, Real.sqrt_one]

end BMSZ.Analysis.Positive.ANCoordinates
