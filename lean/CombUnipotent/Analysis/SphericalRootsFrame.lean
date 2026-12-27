import CombUnipotent.Analysis.SphericalRootsDifferential
import CombUnipotent.Analysis.CartanTangentAction

/-! # Contraction and separation in the tangent frame of the Cartan integral -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Topology Filter Polar Polar.Tangent

variable {R : Signature} {n m : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}

/-- Projection to the matrix group may have a discrete kernel.
The coordinate argument only uses local injectivity. -/
structure Realization (A : Axis G R) (T : Frame R m K B) where
  proj : G →* H
  continuous : Continuous proj
  local_inj : ∃ U ∈ 𝓝 (1 : G), Set.InjOn proj U
  scales : T.Scales (proj ∘ A.a)

namespace Realization
variable (V : Realization A T)

def z (g : G) := T.chart (V.proj g)

omit [IsTopologicalGroup G] in
theorem cont : Continuous V.z := T.chart_cont.comp V.continuous

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem zero : V.z 1 = 0 := by rw [z,map_one,T.chart_one]

omit [IsTopologicalGroup G] in
theorem inj : ∃ U ∈ 𝓝 (1 : G), Set.InjOn V.z U := by
  obtain ⟨U,hu,hi⟩ := V.local_inj
  obtain ⟨W,hw,hone,hj⟩ := T.chart_inj
  have ha : V.proj ⁻¹' W ∈ 𝓝 (1 : G) :=
    (hw.preimage V.continuous).mem_nhds (by simpa using hone)
  exact ⟨U ∩ (V.proj ⁻¹' W),inter_mem hu ha,fun _ hx _ hy he ↦
    hi hx.1 hy.1 (hj hx.2 hy.2 he)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem scale (t : Coord R.rank) (g : G) :
    V.z ((A.a t)⁻¹ * g * A.a t) = action R m t (V.z g) := by
  apply T.inj
  have hs := V.scales t (V.z g)
  rw [Function.comp_apply] at hs
  rw [z,T.chart_spec,← map_inv,mul_inv_rev,mul_inv_rev,inv_inv]
  calc
    _ = T.ρ (V.proj (A.a t)⁻¹) * (T.Φ (V.z g) * T.ρ (V.proj (A.a t))) := by
      simp only [z,T.chart_spec,map_mul,map_inv,sub_mul,mul_sub,mul_assoc]
    _ = _ := by rw [hs,← mul_assoc,← map_mul,map_inv,inv_mul_cancel,map_one,one_mul]

theorem tends {g : G} (hg : g ∈ A.N) (i : Axes R m) :
    Tendsto (fun s : ℝ ↦ action R m (s • height R) (V.z g) i) atTop (𝓝 0) := by
  have ht := (((continuous_apply i).comp V.cont).tendsto _).comp (A.limit hg)
  simpa only [Function.comp_def,V.zero,Pi.zero_apply,Axis.flow,V.scale] using ht

theorem vanishes {g : G} (hg : g ∈ A.N) (i : R.Positive) :
    V.z g (.inl (.inl (.inl i))) = 0 := by
  let f := fun s : ℝ ↦ R.rootVal (s • height R) i
  have hd : Tendsto (fun s ↦ exp (-f s)) atTop (𝓝 0) := by
    have he (s) : f s = s * R.rootVal (height R) i :=
      (R.rootLin i).map_smul s _
    simp only [he]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_mul_const (positive_root R i) tendsto_id)
  have he := hd.mul (V.tends hg (.inl (.inl (.inl i))))
  rw [mul_zero] at he
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds he
  refine Eventually.of_forall fun s ↦ ?_
  simp only [f,action,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem center {g : G} (hg : g ∈ A.N) (i : Fin m) :
    V.z g (.inl (.inr i)) = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (V.tends hg (.inl (.inr i)))

theorem radial {g : G} (hg : g ∈ A.N) (i : Fin R.rank) :
    V.z g (.inr i) = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (V.tends hg (.inr i))

theorem separates : Set.InjOn V.z A.N := by
  obtain ⟨U,hu,hi⟩ := V.inj
  intro x hx y hy he
  obtain ⟨s,hx',hy'⟩ := (((A.limit hx).eventually (eventually_mem_set.mpr hu)).and
    ((A.limit hy).eventually (eventually_mem_set.mpr hu))).exists
  have hh : A.flow s x = A.flow s y := hi hx' hy'
    (by rw [Axis.flow,Axis.flow,V.scale,V.scale,he])
  exact mul_left_cancel (mul_right_cancel hh)

variable (o)

def project : Space R m →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i ↦ (2:ℝ)⁻¹ •
    ContinuousLinearMap.proj (.inl (.inl (.inr (o i))))

def y := project (m := m) o ∘ V.z

theorem sep : Set.InjOn (V.y o) A.N := by
  intro x hx y hy he
  apply V.separates hx hy
  ext i
  rcases i with (((a|a)|i)|i)
  · rw [V.vanishes hx,V.vanishes hy]
  · obtain ⟨i,rfl⟩ := o.surjective a
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)⁻¹ ≠ 0) (congrFun he i)
  · rw [V.center hx,V.center hy]
  · rw [V.radial hx,V.radial hy]

end Realization
end BMSZ.Analysis.Positive.ClassicalRoots
