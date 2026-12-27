import CombUnipotent.Analysis.SphericalRootsNormalize

/-! # Integrating the radial differential and lifting it across a local cover -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter
open scoped Matrix

variable {R : Signature} {m : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B} {a : Coord R.rank → H}

namespace Directions
variable (D : Directions T a)

omit [FiniteDimensional ℝ B] in
include D in
theorem commutes (t v : Coord R.rank) :
    T.Φ (Polar.Tangent.axis R m v) * T.ρ (a t) =
      T.ρ (a t) * T.Φ (Polar.Tangent.axis R m v) := by
  rw [D.scales]
  have he : action R m t (Polar.Tangent.axis R m v) = Polar.Tangent.axis R m v := by
    ext i
    rcases i with (((i|i)|i)|i) <;> simp [Polar.Tangent.axis,action]
  rw [he]

omit [FiniteDimensional ℝ B] in
include D in
theorem line (v : Coord R.rank) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ T.ρ (a (s • v)))
      (T.ρ (a (r • v)) * T.Φ (Polar.Tangent.axis R m v)) r := by
  have he : HasDerivAt (fun s : ℝ ↦ s • v) v r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const v
  have hd := (D.radial.smooth.differentiable one_ne_zero (r • v)).hasFDerivAt
  rw [← D.radial.deriv]
  exact hd.comp_hasDerivAt r he

theorem integrate (k : K) (t s : Coord R.rank)
    (hs : D.hom k *ᵥ Polar.Tangent.axis R m t = Polar.Tangent.axis R m s) :
    ∀ r : ℝ, (k:H) * a (r • t) * (k:H)⁻¹ = a (r • s) := by
  have he := D.conjugate k (Polar.Tangent.axis R m t)
  rw [hs] at he
  have h : T.Φ (Polar.Tangent.axis R m t) * T.ρ (k:H)⁻¹ =
      T.ρ (k:H)⁻¹ * T.Φ (Polar.Tangent.axis R m s) := by
    rw [he,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  let f := fun r : ℝ ↦ T.ρ (a (r • t)) * T.ρ (k:H)⁻¹ * T.ρ (a (r • (-s)))
  have hf (r : ℝ) : HasDerivAt f 0 r := by
    have hr := ((D.line t r).mul_const (T.ρ (k:H)⁻¹)).mul (D.line (-s) r)
    have hz : T.ρ (a (r • t)) * T.Φ (Polar.Tangent.axis R m t) * T.ρ (k:H)⁻¹ *
        T.ρ (a (r • (-s))) +
      T.ρ (a (r • t)) * T.ρ (k:H)⁻¹ *
        (T.ρ (a (r • (-s))) * T.Φ (Polar.Tangent.axis R m (-s))) = 0 := by
      rw [mul_assoc _ (T.Φ _),h,map_neg,map_neg,mul_neg,mul_neg,
        ← mul_assoc _ (T.ρ (k:H)⁻¹),mul_assoc _ (T.Φ _),D.commutes,add_neg_cancel]
    rw [hz] at hr
    exact hr
  intro r
  have hh := is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt)
    (fun x ↦ (hf x).deriv) r 0
  simp only [f,smul_neg,D.neg,zero_smul,D.zero,map_one,inv_one,one_mul,mul_one] at hh
  have hu : a (r • t) * (k:H)⁻¹ * (a (r • s))⁻¹ = (k:H)⁻¹ :=
    T.faithful (by rw [map_mul,map_mul]; exact hh)
  rw [mul_inv_eq_iff_eq_mul] at hu
  rw [mul_assoc,hu,mul_inv_cancel_left]

include D in
theorem normalize (ho : Orthogonal T) (k : K) (hc : Commute (a (height R)) (k : H))
    (t : Coord R.rank) :
    ∃ s, ∀ r : ℝ, (k:H) * a (r • t) * (k:H)⁻¹ = a (r • s) :=
  (D.axis_vector ho k hc t).imp fun s hs ↦ D.integrate k t s hs

end Directions

namespace Realization
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Axis G R} (V : Realization A T)

omit [IsTopologicalGroup G] in
theorem powers (t : Coord R.rank) (i : ℕ) : A.a ((i : ℝ) • t) = A.a t ^ i := by
  induction i with
  | zero => rw [Nat.cast_zero,zero_smul,A.zero,pow_zero]
  | succ i ih => rw [Nat.cast_succ,add_smul,one_smul,A.add,ih,pow_succ]

omit [FiniteDimensional ℝ B] in
theorem lift (k : G) (t s : Coord R.rank)
    (h : ∀ r : ℝ, V.proj (k * A.a (r • t) * k⁻¹) = V.proj (A.a (r • s))) :
    k * A.a t * k⁻¹ = A.a s := by
  obtain ⟨U,hu,hi⟩ := V.local_inj
  have ht : Tendsto (fun r : ℝ ↦ k * A.a (r • t) * k⁻¹) (𝓝 0) (𝓝 1) := by
    have hf : Continuous (fun r : ℝ ↦ k * A.a (r • t) * k⁻¹) :=
      (continuous_const.mul (A.cont.comp (continuous_id'.smul continuous_const))).mul continuous_const
    simpa only [zero_smul,A.zero,mul_one,mul_inv_cancel] using hf.tendsto 0
  have hs : Tendsto (fun r : ℝ ↦ A.a (r • s)) (𝓝 0) (𝓝 1) := by
    have hf : Continuous (fun r : ℝ ↦ A.a (r • s)) :=
      A.cont.comp (continuous_id'.smul continuous_const)
    simpa only [zero_smul,A.zero] using hf.tendsto 0
  have he : ∀ᶠ r : ℝ in 𝓝 0, k * A.a (r • t) * k⁻¹ = A.a (r • s) := by
    filter_upwards [ht.eventually (eventually_mem_set.mpr hu),
      hs.eventually (eventually_mem_set.mpr hu)] with r hr hr'
    exact hi hr hr' (h r)
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually he).exists
  have hp := congrArg (fun g ↦ g^(j+1)) hj
  have hn : (j:ℝ) + 1 ≠ 0 := by positivity
  simpa only [conj_pow,← powers,Nat.cast_succ,smul_smul,mul_one_div_cancel hn,one_smul] using hp

end Realization
end BMSZ.Analysis.Positive.ClassicalRoots
