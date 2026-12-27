import CombUnipotent.Analysis.OpenCellGeometryKernelCriterion

/-! # Extension by zero in a locally trivial complex line bundle -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open ContDiff Filter Topology
open scoped Classical

variable {I Y Y₀ V : Type*} [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : Y → Y₀}

/-- Bundle charts parametrized by the full coordinate space. Values of z
outside U are immaterial. The cocycle is defined on pairs in the same fiber. -/
structure Bundle (pr : Y → Y₀) (I V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  U : I → Set Y₀
  lift : I → V → Y
  z : I → Y₀ → V
  C : Y → Y → ℂ
  cover : ∀ y, ∃ i, y ∈ U i
  isOpen : ∀ i, IsOpen (U i)
  source : ∀ i x, pr (lift i x) ∈ U i
  target : ∀ i y, y ∈ U i → pr (lift i (z i y)) = y
  coord : ∀ i, ContinuousOn (z i) (U i)
  projection : ∀ i, Continuous (fun x ↦ pr (lift i x))
  overlap : ∀ i j x, pr (lift j x) ∈ U i →
    ContDiffAt ℝ ∞ (fun t ↦ z i (pr (lift j t))) x
  transition : ∀ i j x, pr (lift j x) ∈ U i →
    ContDiffAt ℝ ∞ (fun t ↦ C (lift j t) (lift i (z i (pr (lift j t))))) x
  cocycle : ∀ x y w, pr x = pr y → pr y = pr w → C x y * C y w = C x w

namespace Bundle
variable (P : Bundle pr I V)

def Smooth (s : Y → ℂ) : Prop :=
  (∀ x y, pr x = pr y → s x = P.C x y * s y) ∧
    ∀ i, ContDiff ℝ ∞ (fun v ↦ s (P.lift i v))

def CompactOver (pr : Y → Y₀) (s : Y → ℂ) : Prop :=
  ∃ K : Set Y₀, IsCompact K ∧ ∀ y, s y ≠ 0 → pr y ∈ K

def extend (i : I) (a : Y → ℂ) (f : V → ℂ) (y : Y) : ℂ :=
  if pr y ∈ P.U i then a y * f (P.z i (pr y)) else 0

omit [T2Space Y₀] [FiniteDimensional ℝ V] in
theorem supported (i : I) (a : Y → ℂ) {f : V → ℂ} (hs : HasCompactSupport f) :
    CompactOver pr (P.extend i a f) := by
  refine ⟨_,(show IsCompact (tsupport f) from hs).image (P.projection i),fun y hy ↦ ?_⟩
  by_cases h : pr y ∈ P.U i
  · exact ⟨P.z i (pr y),subset_tsupport _ (fun h₀ ↦ hy (by simp [extend,h,h₀])),
      P.target i _ h⟩
  · simp [extend,h] at hy

omit [FiniteDimensional ℝ V] in
theorem local_smooth (i : I) (a : Y → ℂ)
    (ha : ∀ j x, pr (P.lift j x) ∈ P.U i →
      ContDiffAt ℝ ∞ (fun t ↦ a (P.lift j t)) x) {f : V → ℂ}
    (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (j : I) :
    ContDiff ℝ ∞ (fun x ↦ P.extend i a f (P.lift j x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : pr (P.lift j x) ∈ P.U i
  · apply ((ha j x hx).mul (hf.contDiffAt.comp x (P.overlap i j x hx))).congr_of_eventuallyEq
    filter_upwards [(P.projection j).continuousAt ((P.isOpen i).mem_nhds hx)] with t ht
    change pr (P.lift j t) ∈ P.U i at ht
    simp [extend,ht]
  · let K := (fun t ↦ pr (P.lift i t)) '' tsupport f
    have hk : IsClosed K := ((show IsCompact (tsupport f) from hs).image (P.projection i)).isClosed
    have hn : pr (P.lift j x) ∉ K := by
      rintro ⟨t,_,ht⟩
      exact hx (ht ▸ P.source i t)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(P.projection j).continuousAt (hk.isOpen_compl.mem_nhds hn)] with t ht
    by_cases h : pr (P.lift j t) ∈ P.U i
    · have h₀ : f (P.z i (pr (P.lift j t))) = 0 := by
        by_contra hz
        exact ht ⟨_,subset_tsupport _ hz,P.target i _ h⟩
      simp [extend,h,h₀]
    · simp [extend,h]

def factor (i : I) (y : Y) : ℂ := P.C y (P.lift i (P.z i (pr y)))

omit [FiniteDimensional ℝ V] in
theorem smooth_extension (i : I) {f : V → ℂ}
    (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    P.Smooth (P.extend i (P.factor i) f) := by
  refine ⟨fun x y h ↦ ?_,P.local_smooth i _ (P.transition i) hs hf⟩
  by_cases hy : pr y ∈ P.U i
  · simp only [extend,h,hy,ite_true,factor,← mul_assoc]
    rw [P.cocycle x y _ h (P.target i _ hy).symm]
  · simp [extend,h,hy]

end Bundle
end BMSZ.Analysis.OpenCell.Kernel
