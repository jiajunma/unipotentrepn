import CombUnipotent.Analysis.OpenCellCompactExtensionFirst

/-! # The scalar Schwartz extension frame in the matrix model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace K] [CompactSpace K] [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
  [IsTopologicalGroup H] [IsTopologicalGroup G]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace K]
  {p : J → Ω} {δ : J → ℝ≥0} {dk : Measure K}
variable [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [MeasurableMul S] [FirstCountableTopology H]
  {ds : Measure S} [ds.IsMulLeftInvariant] [SFinite ds] [IsFiniteMeasureOnCompacts ds]
  {θ : S → ℂ} {F : Type*} {W : F → H → ℂ} {Y₀ : Set (ℝ → K)}

omit [FirstCountableTopology H] [IsTopologicalGroup H]
  [IsTopologicalGroup G] [TopologicalSpace G] in
theorem generator_bound (m : G →* H) (hB : IsProperMap (graph B)) (hj : Continuous j)
    (f) (hf : f ∈ generators B) :
    Continuous f ∧ Grows (rep m j) (gauge m B) f := by
  obtain ⟨L,rfl⟩ := hf
  obtain ⟨C,hC,h₀⟩ := size_rep m hB hj
  let N := L.toContinuousLinearMap
  refine ⟨N.continuous.comp hB.continuous,1,‖N‖*C,
    mul_nonneg (norm_nonneg N) (zero_le_one.trans hC),fun z ↦ ?_⟩
  rw [pow_one,mul_assoc]
  exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((show ‖graph B (rep m j z)‖ ≤ size B _ from le_add_of_nonneg_left zero_le_one).trans
      (h₀ z)) (norm_nonneg N))

theorem frame {I : Type*} (R : OrbitModel P p i δ dk)
    (M : Diagonal Y P T a b) (L₀ : Splitting b c T B)
    (h : Derived B W) (hD : ∀ d ∈ Y₀, Direction d)
    (hY : ∀ d ∈ Y₀, ∃ X₀, HasDerivAt (fun t ↦ T (i (d t))) X₀ 0)
    (V : Diagonal.Forms Y T I) (he : V.Extends)
    (hB : IsProperMap (graph B)) (hm : IsProperMap m) (hj : Continuous j)
    (hb : Continuous b) (hT : Continuous T) {d : ℝ}
    (hc : ∀ t : P, ‖c t‖ = |(planeEnd Y T t).det| ^ d) (hc' : Continuous c)
    (hη : IsProperMap η) (hθ : Packing.Polynomial B η θ)
    (ht : Continuous θ) (hs : ∀ x, ∃ u, Continuous u ∧ Decays B u ∧
      ∀ y, W x y = Packing.average ds η θ u y) :
    Frame b c i (rep m j) (gauge m B) (generators B) (Set.range W) Y₀ := by
  refine ⟨atlas R M V he hB hm hj hb hT hc hc',hD,?_,
    fun f hf ↦ (generator_bound m hB hj f hf).1,
    fun f hf ↦ (generator_bound m hB hj f hf).2,?_,?_⟩
  · intro d hd
    obtain ⟨_,hv⟩ := hY d hd
    exact L₀.toFirst M R.compact (hD d hd) hv h
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,hd,e⟩ := hs x
    rw [funext e]
    exact average_continuous (Y := Y) hB hη hθ ht hd hu
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,hd,e⟩ := hs x
    rw [funext e]
    exact average_fast (Y := Y) hB hη hθ ht hd hu hj

end Extension
end Compact
end BMSZ.Analysis.OpenCell
