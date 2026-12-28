import CombUnipotent.Theory.MixedIntegralRadii

/-! # A simultaneous approximation lemma for a finite table of samples -/

noncomputable section

namespace BMSZ.Theory.MixedIntegral
open Filter Topology
open scoped Classical

namespace Sampling

variable {E Z : Type*} [TopologicalSpace E] {v : Z → E}
  {I J : Type} {n : ℕ}

theorem dense_table (h : DenseRange v) :
    DenseRange (fun z : I → J → Z ↦ fun i j ↦ v (z i j)) :=
  DenseRange.piMap (f := fun _ : I ↦ fun z : J → Z ↦ fun j ↦ v (z j))
    (fun _ ↦ DenseRange.piMap (f := fun _ : J ↦ v) (fun _ ↦ h))

variable [Fintype I]

def gram (w : I → ℝ) (B : E → E → ℂ) (y : I → J → E) (j k : J) :=
  ∑ i, w i • B (y i j) (y i k)

theorem gram_continuous (w : I → ℝ) {B : E → E → ℂ} (hB : Continuous fun p : E × E ↦ B p.1 p.2)
    (j k : J) : Continuous fun y : I → J → E ↦ gram w B y j k := by
  unfold gram
  refine continuous_finsetSum _ (fun i _ ↦ ?_)
  have he (l : J) : Continuous (fun y : I → J → E ↦ y i l) :=
    (continuous_apply l).comp (continuous_apply i)
  have h : Continuous (fun y : I → J → E ↦ B (y i j) (y i k)) :=
    hB.comp ((he j).prodMk (he k))
  exact h.const_smul (w i)

/-- Choose the samples in any prescribed neighbourhood. Both the samples and
the common lower bound for the radii work simultaneously for every entry. -/
theorem simultaneous [Fintype J] (hv : DenseRange v) {B : E → E → ℂ}
    (hB : Continuous fun p : E × E ↦ B p.1 p.2)
    {F : Z → Z → List ℝ → ℂ} (hF : ∀ x y, Tendsto (F x y) (radii n) (𝓝 (B (v x) (v y))))
    (w : I → ℝ) (y : I → J → E) {U : Set (I → J → E)} (hU : U ∈ 𝓝 y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : I → J → Z, (fun i j ↦ v (z i j)) ∈ U ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ rs : List ℝ, rs.length = n → (∀ r ∈ rs, R ≤ r) →
        ∀ j k, ‖gram w B y j k - ∑ i, w i • F (z i j) (z i k) rs‖ < ε := by
  have near : ∀ᶠ y' in 𝓝 y, ∀ j k,
      dist (gram w B y' j k) (gram w B y j k) < ε / 2 :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦
      _root_.Metric.tendsto_nhds.mp (gram_continuous w hB j k).continuousAt _ (half_pos hε)
  obtain ⟨_,⟨z,rfl⟩,hz,ha⟩ :=
    ((mem_closure_iff_frequently.mp (dense_table hv y)).and_eventually
      ((eventually_mem_set.mpr hU).and near)).exists
  refine ⟨z,hz,eventually_radii.mp (eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ ?_)⟩
  let t := fun i l ↦ v (z i l)
  have lim : Tendsto (fun rs ↦ ∑ i, w i • F (z i j) (z i k) rs)
      (radii n) (𝓝 (gram w B t j k)) :=
    tendsto_finsetSum _ fun i _ ↦ (hF (z i j) (z i k)).const_smul (w i)
  filter_upwards [_root_.Metric.tendsto_nhds.mp lim _ (half_pos hε)] with rs hr
  rw [← dist_eq_norm,dist_comm]
  exact lt_of_le_of_lt (dist_triangle _ (gram w B t j k) _)
    ((add_lt_add hr (ha j k)).trans_eq (add_halves ε))

end Sampling

end BMSZ.Theory.MixedIntegral
