import CombUnipotent.Theory.GoodIntegralSupportRegular

/-! # Compact parameters in bounded continuous functions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → P → Y}

theorem Parameter.weight {b : X → P → ℂ} (hb : Parameter b)
    {r : P → ℂ} (hr : Continuous r) : Parameter (fun x p ↦ r p * b x p) := by
  intro p
  obtain ⟨D,_,_,z,F,hz,hF,he⟩ := hb p
  let T (v : X × D × ℂ) := v.2.2 * F (v.1,v.2.1)
  have ht : ContDiff ℝ ∞ T := (contDiff_snd.comp contDiff_snd).mul
    (hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  refine ⟨D × ℂ,inferInstance,inferInstance,fun q ↦ (z q,r q),T,
    hz.prodMk hr.continuousAt,ht,?_⟩
  filter_upwards [he] with q hq
  intro x
  rw [hq]

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem curry_parameters :
    ∃ L : (P × K →ᵇ Y) →L[ℝ] P →ᵇ C(K,Y), ∀ f p k, L f p k = f (p,k) := by
  let C (f : P × K →ᵇ Y) : C(P,C(K,Y)) := f.toContinuousMap.curry
  have hc (f p) : ‖C f p‖ ≤ ‖f‖ :=
    ((C f p).norm_le (norm_nonneg f)).mpr fun k ↦ f.norm_coe_le_norm (p,k)
  let L : (P × K →ᵇ Y) →ₗ[ℝ] P →ᵇ C(K,Y) := {
    toFun := fun f ↦ ofNormedAddCommGroup (C f) (C f).continuous ‖f‖ (hc f)
    map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl }
  have hb (f) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (hc f)
  let L' := LinearMap.mkContinuous (E := P × K →ᵇ Y) (F := P →ᵇ C(K,Y))
    (σ := RingHom.id ℝ) L 1 hb
  exact ⟨L',fun _ _ _ ↦ rfl⟩

theorem Parameter.uniform_compact {b : X → P × K → Y}
    (hb : Parameter b) (hs : UniformSupport b) :
    ∃ T : X → P →ᵇ C(K,Y), ContDiff ℝ ∞ T ∧ ∀ x p k, T x p k = b x (p,k) := by
  obtain ⟨T,hT,hv⟩ := hb.uniform hs
  obtain ⟨L,hL⟩ := curry_parameters (P := P) (K := K) (Y := Y)
  have hl : ContDiff ℝ ∞ L := by apply ContinuousLinearMap.contDiff
  exact ⟨L ∘ T,hl.comp hT,fun x p k ↦ (hL _ _ _).trans (hv x (p,k))⟩

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
