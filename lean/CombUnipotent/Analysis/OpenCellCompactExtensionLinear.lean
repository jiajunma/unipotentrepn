import CombUnipotent.Analysis.OpenCellCompactExtensionSmooth

/-! # A closed graph for the smooth extension map -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {J H : Type*} [Group J] [Group H] {P : Subgroup J} {b : H →* J}
variable {K R : Type*} [Group K] {i : K →* J} {y : R → H} {w : R → ℝ}
  {c : P →* ℂ} {u : J → ℂ} {f : H → ℂ}
variable [TopologicalSpace R] [TopologicalSpace J] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup J] [IsTopologicalGroup H] [CompactSpace K] [T2Space K]
  [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
  [IsTopologicalGroup K]
  {a v : Set (H → ℂ)} {Z : Set (ℝ → K)}
variable {F V : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [FirstCountableTopology V] [CompleteSpace V] [ContinuousSMul ℂ V]
  {l : V →L[ℂ] C(K,ℂ)} {W : F → H → ℂ}

omit [IsUniformAddGroup V] [FirstCountableTopology V] [CompleteSpace V] [ContinuousSMul ℂ V] in
theorem Frame.pointwise (A : Frame b c i y w a v Z)
    (hs : FullScalar l (P.comap i) (fun s ↦ c ⟨i s.val,s.prop⟩) (Extension.smooth Z))
    (hf : Compatible b c f) (hv : f ∈ v) : ∃ u : V, ∀ k, l u k = extendsByZero b c f (i k) := by
  have hu := section_of_compatible hf
  have hj : Jet a v (extendsByZero b c f ∘ b) := (base hf).symm ▸ Jet.section' hv
  let g : C(K,ℂ) := ⟨_,A.continuous hu hj⟩
  have hm : g ∈ Set.range l := by
    refine (hs g).mpr ⟨A.smooth hu hj,fun s k ↦ ?_⟩
    change extendsByZero b c f (i _) = _
    rw [map_mul]
    exact hu.left ⟨i s.val,s.prop⟩ (i k)
  obtain ⟨x,hx⟩ := hm
  exact ⟨x,fun k ↦ congrArg (fun r : C(K,ℂ) ↦ r k) hx⟩

omit [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F] [IsUniformAddGroup F]
  [TopologicalSpace J] [TopologicalSpace H] [IsTopologicalGroup J] [IsTopologicalGroup H]
  [T2Space J] [BaireSpace J] [SigmaCompactSpace P] [SigmaCompactSpace H] in
theorem evaluation {ev : H → F →L[ℂ] ℂ} (he : ∀ h x, ev h x = W x h)
    (b : H →* J) (c : P →* ℂ) (x : J) :
    ∃ L : F →L[ℂ] ℂ, ∀ u, L u = extendsByZero b c (W u) x := by
  by_cases h : x ∈ cell P b
  · refine ⟨c h.choose • ev h.choose_spec.choose,fun u ↦ ?_⟩
    simp [extendsByZero,h,he]
  exact ⟨0,fun u ↦ by simp [extendsByZero,h]⟩

theorem Frame.linear (A : Frame b c i y w a v Z)
    (hs : FullScalar l (P.comap i) (fun s ↦ c ⟨i s.val,s.prop⟩) (Extension.smooth Z))
    (hl : Function.Injective l) {ev : H → F →L[ℂ] ℂ} (he : ∀ h x, ev h x = W x h)
    (hf : ∀ x, Compatible b c (W x)) (hv : ∀ x, W x ∈ v) :
    ∃ T : F →L[ℂ] V, ∀ x k, l (T x) k = extendsByZero b c (W x) (i k) := by
  choose t ht using fun x ↦ A.pointwise hs (hf x) (hv x)
  choose E hE using fun k ↦ evaluation he b c (i k)
  have h (x k) : l (t x) k = E k x := (ht x k).trans (hE k x).symm
  let T : F →ₗ[ℂ] V := {
    toFun := t
    map_add' := fun x y ↦ hl (ContinuousMap.ext fun k ↦ by simp [h])
    map_smul' := fun r x ↦ hl (ContinuousMap.ext fun k ↦ by simp [h]) }
  have := frechet_baire F
  have hc : Continuous T := by
    apply continuous_of_graph
    intro x y z hz hzy
    apply hl
    apply ContinuousMap.ext
    intro k
    change l (t x) k = _
    rw [h]
    refine tendsto_nhds_unique (((E k).continuous.tendsto x).comp hz) ?_
    have ht := ((continuous_eval_const k).comp l.continuous).tendsto y |>.comp hzy
    simpa only [Function.comp_def,show ∀ x, T x = t x from fun _ ↦ rfl,h] using ht
  exact ⟨⟨T,hc⟩,ht⟩


variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace K] {p : J → Ω}
  {δ : J → ℝ≥0} {dk : Measure K} {f' : V → H → ℂ}

theorem Frame.actual (A : Frame b c i y w a v Z)
    (R₀ : OrbitModel P p i δ dk) (L : Values P i b l f')
    (hl : Function.Injective L.value) (hc : ∀ t : P, L.scalar t = c t)
    (hs : FullScalar l (P.comap i) (fun s ↦ c ⟨i s.val,s.prop⟩) (Extension.smooth Z))
    {ev : H → F →L[ℂ] ℂ} (he : ∀ h x, ev h x = W x h)
    (hf : ∀ x, Compatible b c (W x)) (hv : ∀ x, W x ∈ v) :
    ∃ T : F →L[ℂ] V, (∀ x z, L.value (T x) z = extendsByZero b c (W x) z) ∧
      ∀ x h, f' (T x) h = W x h := by
  obtain ⟨T,hT⟩ := A.linear hs (L.faithful R₀ hl) he hf hv
  have h (x : F) (z : J) : L.value (T x) z = extendsByZero b c (W x) z := by
    obtain ⟨k,hk⟩ := R₀.onto (p z)
    let t : P := ⟨_,(R₀.quotient _ _).mp hk.symm⟩
    have e : z = t * i k := (inv_mul_cancel_right _ _).symm
    rw [e,L.left _ t.prop,hc,L.compact,hT,(section_of_compatible (hf x)).left]
  refine ⟨T,h,fun x z ↦ ?_⟩
  rw [← L.target,h]
  exact congrFun (base (hf x)) z

end Extension
end Compact
end BMSZ.Analysis.OpenCell
