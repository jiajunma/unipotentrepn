import CombUnipotent.Analysis.SphericalRootsFour

/-! # The conjugate path uses only the opposite root block -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {u : G}
  (hu : ∀ s : ℝ, A.a (s • height R) * u = u * A.a (-(s • height R)))

namespace Realization
variable (V)

include hu in
theorem backward {g : G} (hg : g ∈ A.N) (i : Axes R m) :
    Tendsto (fun s : ℝ ↦ action R m (-(s • height R)) (V.z (u*g*u⁻¹)) i) atTop (𝓝 0) := by
  have h := ((A.limit hg).const_mul u).mul_const u⁻¹
  rw [mul_one,mul_inv_cancel] at h
  have he (s : ℝ) : u * A.flow s g * u⁻¹ =
      (A.a (-(s • height R)))⁻¹ * (u*g*u⁻¹) * A.a (-(s • height R)) := by
    have ha := hu s
    rw [A.neg] at ha
    have hb := congrArg Inv.inv ha
    rw [mul_inv_rev,mul_inv_rev,inv_inv] at hb
    rw [A.neg,inv_inv,← mul_assoc,← mul_assoc,ha,mul_assoc _ u⁻¹,hb]
    simp only [Axis.flow,mul_assoc]
  have ht := (((continuous_apply i).comp V.cont).tendsto _).comp h
  simpa only [Function.comp_def,V.zero,Pi.zero_apply,he,V.scale] using ht

include hu in
theorem vanishes_reverse {g : G} (hg : g ∈ A.N) (i : R.Positive) :
    V.z (u*g*u⁻¹) (.inl (.inl (.inr i))) = 0 := by
  let f := fun s : ℝ ↦ R.rootVal (s • height R) i
  have hd : Tendsto (fun s ↦ exp (-f s)) atTop (𝓝 0) := by
    have he (s) : f s = s * R.rootVal (height R) i :=
      (R.rootLin i).map_smul s _
    simp only [he]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_mul_const (positive_root R i) tendsto_id)
  have he := hd.mul (V.backward hu hg (.inl (.inl (.inr i))))
  rw [mul_zero] at he
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds he
  refine Eventually.of_forall fun s ↦ ?_
  have hh : R.rootVal (-(s • height R)) i = -f s := map_neg (R.rootLin i) _
  simp only [action,hh,neg_neg,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

end Realization

namespace RootPath
variable (U : RootPath V o)
include hu

theorem backward_zero (x : Coord n) (i : R.Positive) :
    (U.path.conj (V.proj u)).tangent x (.inl (.inl (.inr i))) = 0 := by
  apply Probe.chart_zero
  intro y
  have he := V.vanishes_reverse hu (U.observable.germ.mem y) i
  change T.chart (V.proj u * V.proj (U.u y) * (V.proj u)⁻¹) _ = _
  rw [← map_inv,← map_mul,← map_mul]
  exact he

theorem backward_center (x : Coord n) (i : Fin m) :
    (U.path.conj (V.proj u)).tangent x (.inl (.inr i)) = 0 := by
  apply Probe.chart_zero
  intro y
  have he := V.backward hu (U.observable.germ.mem y) (.inl (.inr i))
  change T.chart (V.proj u * V.proj (U.u y) * (V.proj u)⁻¹) _ = _
  rw [← map_inv,← map_mul,← map_mul]
  exact tendsto_nhds_unique tendsto_const_nhds he

theorem backward_radial (x : Coord n) (i : Fin R.rank) :
    (U.path.conj (V.proj u)).tangent x (.inr i) = 0 := by
  apply Probe.chart_zero
  intro y
  have he := V.backward hu (U.observable.germ.mem y) (.inr i)
  change T.chart (V.proj u * V.proj (U.u y) * (V.proj u)⁻¹) _ = _
  rw [← map_inv,← map_mul,← map_mul]
  exact tendsto_nhds_unique tendsto_const_nhds he

end RootPath
end BMSZ.Analysis.Positive.ClassicalRoots
