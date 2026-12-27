import CombUnipotent.Analysis.OpenCellCompactOrbitWitt

/-! # Openness of the orbit in the compact flag -/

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
namespace Diagonal
variable {I : Type*}
variable {K Ω : Type*} [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
  (R : OrbitModel P p i δ dk) (M : Diagonal Y P T a b)
include R M

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] in
theorem range_eq (hD : Double P δ a b m) :
    Set.range (p ∘ lift a b j) = Set.range (p ∘ b) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,cell_lift R hD z⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨g,k,s,e⟩ := Q.factor u
    refine ⟨(k,g⁻¹),?_⟩
    rw [Function.comp_apply,Function.comp_apply,e,map_mul,R.left (M.small _)]
    exact (cell_lift R hD (j := j) (k,g⁻¹)).symm

variable (W : Forms Y T I) (he : W.Extends)
include W he

omit [FiniteDimensional ℝ Z] in
theorem mem {t} (ht : minor Y T t⁻¹ ≠ 0) : p t ∈ Set.range (p ∘ b) := by
  obtain ⟨k,hk⟩ := M.transverse W he ht
  refine ⟨k⁻¹,Eq.symm ((R.quotient _ _).mpr ?_)⟩
  simpa only [map_inv,inv_inv,mul_inv_rev] using P.inv_mem hk

omit [FiniteDimensional ℝ Z] in
theorem open_range [IsTopologicalGroup J] (hT : Continuous T) :
    IsOpen (p ⁻¹' (Set.range (p ∘ b))) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨k,hk⟩
  let w := t * (b k)⁻¹
  have hw : w ∈ P := (R.quotient _ _).mp hk.symm
  have hc : Continuous fun y ↦ minor Y T (w⁻¹ * y * (b k)⁻¹)⁻¹ :=
    (minor_cont Y hT).comp ((continuous_const.mul continuous_id).mul continuous_const).inv
  have hn : minor Y T (w⁻¹ * t * (b k)⁻¹)⁻¹ ≠ 0 := by
    rw [mul_assoc,show t * (b k)⁻¹ = w from rfl,inv_mul_cancel,inv_one,minor_one]
    exact one_ne_zero
  filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hn] with y hy
  obtain ⟨v,hv⟩ := mem R M W he (t := w⁻¹*y*(b k)⁻¹) hy
  have hp := R.right hv (b k)
  simp only [inv_mul_cancel_right,R.left (P.inv_mem hw)] at hp
  exact ⟨v*k,by rw [Function.comp_apply,map_mul]; exact hp⟩

omit [FiniteDimensional ℝ Z] in
theorem open_cell [IsTopologicalGroup J] [CompactSpace K] [T2Space Ω] (hT : Continuous T)
    (hD : Double P δ a b m) : IsOpen (Set.range (p ∘ lift a b j)) := by
  rw [range_eq R M hD]
  have hc := R.projection.comp R.compact
  have hs := ((open_range R M W he hT).preimage R.compact).isClosed_compl
  have hq := hc.isClosedMap _ hs
  rw [show i ⁻¹' (p ⁻¹' Set.range (p ∘ b)) = (p ∘ i) ⁻¹' Set.range (p ∘ b) from rfl,
    ← Set.preimage_compl,Set.image_preimage_eq _ R.onto] at hq
  exact isClosed_compl_iff.mp hq

end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
