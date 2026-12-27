import CombUnipotent.Analysis.OpenCellCompactAtlas

/-! # Scalar restriction to the full-measure open cell -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {H Y I : Type*} [TopologicalSpace Y] [T2Space Y]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → Y} {P : Bundle pr I V}

variable {F F' K G : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] {dk : Measure K} [dk.IsOpenPosMeasure]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [AddCommGroup F'] [Module ℂ F'] [TopologicalSpace F']
  {ev : H → F →L[ℂ] ℂ} {l : F' →L[ℂ] C(K,ℂ)} {a : F →L[ℂ] F'}
  {v : F → H → ℂ}

/-- In the large compact model an almost-everywhere representative in
the open cell suffices. No regular choice of representatives is used. -/
structure Restriction (dk : Measure K) (v : F → H → ℂ)
    (a : F →L[ℂ] F') (l : F' →L[ℂ] C(K,ℂ)) (P : Bundle pr I V) where
  value : F' → H → ℂ
  smooth : ∀ f, P.Smooth (value f)
  open_cell : ∀ᵐ k ∂dk, ∃ y c, ∀ f, l f k = c * value f y
  extension : ∀ f y, value (a f) y = v f y

namespace Restriction

variable (R : Restriction dk v a l P)
include R

omit [CompactSpace K] [T2Space Y] [FiniteDimensional ℝ V] in
theorem detects (hl : Function.Injective l)
    (f g) (h : ∀ y, R.value f y = R.value g y) : f = g := by
  apply hl
  apply DFunLike.coe_injective
  refine Measure.eq_of_ae_eq (μ := dk) ?_ (l f).continuous (l g).continuous
  filter_upwards [R.open_cell] with k hk
  obtain ⟨y,c,he⟩ := hk
  rw [he,he,h]

omit [CompactSpace K] [dk.IsOpenPosMeasure] [T2Space Y] [FiniteDimensional ℝ V] in
theorem product (hv : ∀ y f, ev y f = v f y) (hc : P.Contains ev)
    (f : F') {b} (hb : Profile P b) :
    ∃ f₀, ∀ y, R.value (a f₀) y = (b (pr y) : ℂ) * R.value f y := by
  let s := fun y ↦ (b (pr y) : ℂ) * R.value f y
  have hs : P.Smooth s := by
    constructor
    · intro y z h
      unfold s
      rw [(R.smooth f).1 y z h,h,mul_left_comm]
    · intro i
      exact (Complex.ofRealCLM.contDiff.comp (hb.smooth i)).mul ((R.smooth f).2 i)
  have hk : Bundle.CompactOver pr s := by
    refine ⟨tsupport b,hb.compact,fun y hy ↦ subset_tsupport _ ?_⟩
    intro h
    exact hy (by simp [s,h])
  obtain ⟨f₀,h₀⟩ := hc s hs hk
  exact ⟨f₀,fun y ↦ by rw [R.extension,← hv,h₀]⟩

theorem tests [SigmaCompactSpace Y] (hv : ∀ y f, ev y f = v f y) (hc : P.Contains ev) :
    TestsOn dk a l := by
  intro f
  obtain ⟨b,hb,he⟩ := profile_cover P
  choose f₀ hf using fun n ↦ R.product hv hc f (hb n)
  refine ⟨f₀,fun n ↦ ?_,?_⟩
  · have h : (fun k ↦ max ‖l (a (f₀ n)) k‖ ‖l f k‖) =ᵐ[dk] (fun k ↦ ‖l f k‖) := by
      filter_upwards [R.open_cell] with k hk
      obtain ⟨y,c,hy⟩ := hk
      rw [max_eq_right]
      rw [hy,hy,hf,mul_left_comm,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ((hb n).range _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hb n).range _).2
    have hh := Measure.eq_of_ae_eq h
      ((l (a (f₀ n))).continuous.norm.max (l f).continuous.norm) (l f).continuous.norm
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro k
    exact (max_eq_right_iff.mp (congrFun hh k)).trans ((l f).norm_coe_le_norm k)
  filter_upwards [R.open_cell] with k hk
  obtain ⟨y,c,hy⟩ := hk
  apply tendsto_const_nhds.congr'
  filter_upwards [he (pr y)] with n hn
  rw [hy,hy,hf,hn,Complex.ofReal_one,one_mul]

end Restriction
end Compact
end BMSZ.Analysis.OpenCell
