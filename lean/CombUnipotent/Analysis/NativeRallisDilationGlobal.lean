import CombUnipotent.Analysis.NativeRallisDilationVariation
import CombUnipotent.Analysis.NativeRallisDilationAxis

/-! # A uniform displacement estimate on the compact group -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {T : K →* A} {S : Subgroup K} {L : A →L[ℝ] B} {V : Submodule ℝ A}

theorem small_set {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {P : X → Prop} (h : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ ε > 0, ∀ x, f x < ε → P x := by
  let t := (interior {x | P x})ᶜ
  have hc : IsCompact (f '' t) := (isOpen_interior.isClosed_compl.isCompact).image hf
  have hz : (0:ℝ) ∉ f '' t := by
    rintro ⟨x,hx,he⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x he))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨ε,hε,fun x hx ↦ ?_⟩
  by_contra hn
  have ht : x ∈ t := fun hm ↦ hn (interior_subset hm)
  have hm : f x ∈ Metric.ball 0 ε := by simpa [Real.dist_eq,abs_of_nonneg (hp x)] using hx
  exact he hm ⟨x,ht,rfl⟩

open Cayley
variable [T1Space K]

theorem displacement (hT : Continuous T) (hk : {k | T k = 1}.Finite)
    (hr : ∀ᶠ k in 𝓝 (1:K), read (T k) ∈ V)
    (hs : ∀ᶠ x : V in 𝓝 0, L x.val = 0 → L (chart x.val) = 0)
    (hi : ∀ᶠ x : V in 𝓝 0, chart x.val ∈ Set.range T)
    (he : ∀ k, k ∈ S ↔ L (T k) = 0)
    (hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : K, ∀ m : S,
      ‖L (T (k*m.val))‖ ≤ B * ‖L (T k)‖) :
    Displacement T S (fun k ↦ ‖L (T k⁻¹)‖) := by
  intro U hU
  obtain ⟨C,hC,h⟩ := correct_local hT hk hr hs hi he hU
  obtain ⟨b,hb,hb'⟩ := hg
  let W := {k : K | ∃ m : S, k*m.val ∈ U ∧ ‖T (k*m.val)-1‖ ≤ C * ‖L (T k)‖}
  let δ := fun k : K ↦ ‖L (T k⁻¹)‖
  have hd : Continuous δ := (L.continuous.comp (hT.comp continuous_inv)).norm
  have hu (k) (hk : δ k = 0) : ∀ᶠ y in 𝓝 k, ∃ m : S, y⁻¹*m.val ∈ W := by
    have hx : k ∈ S := inv_mem_iff.mp ((he k⁻¹).mpr (norm_eq_zero.mp hk))
    have ht : Tendsto (fun y ↦ y⁻¹*k) (𝓝 k) (𝓝 1) := by
      exact (continuous_inv.mul continuous_const).tendsto' _ _ (inv_mul_cancel k)
    filter_upwards [ht (show W ∈ 𝓝 1 from h)] with y hy
    exact ⟨⟨k,hx⟩,hy⟩
  obtain ⟨ε,hε,h₀⟩ := small_set hd (fun _ ↦ norm_nonneg _) hu
  refine ⟨C*b,ε,by positivity,hε,fun k hk ↦ ?_⟩
  obtain ⟨m,n,hn,hp⟩ := h₀ k hk
  refine ⟨m*n,?_,?_⟩
  · rwa [Subgroup.coe_mul,← mul_assoc]
  rw [Subgroup.coe_mul,← mul_assoc,mul_assoc C b]
  exact hp.trans (mul_le_mul_of_nonneg_left (hb' _ m) hC)

end BMSZ.Analysis.StarExact.Dilation
