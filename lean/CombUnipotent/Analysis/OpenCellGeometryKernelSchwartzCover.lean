import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzSmooth

/-! # Finite patch realization implies compact section realization -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H I Y₀ V : Type*} [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {P : Bundle pr I V}
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {ev : H → F →L[ℂ] ℂ} [FiniteDimensional ℝ V]

def Realizes (P : Bundle pr I V) (ev : H → F →L[ℂ] ℂ) : Prop :=
  ∀ i (f : V → ℂ), HasCompactSupport f → ContDiff ℝ ∞ f →
    ∃ u, ∀ y, ev y u = P.extend i (P.factor i) f y

def bump (P : Bundle pr I V) (i : I × V) (y : Y₀) : ℂ :=
  P.cutoff i y * Bundle.β i.2 (P.z i.1 y)

theorem Realizes.finite (h : Realizes P ev) {s : H → ℂ} (hs : P.Smooth s)
    (J : Finset (I × V)) :
    ∃ u, ∀ y, ev y u = (1 - ∏ i ∈ J, (1 - bump P i (pr y))) * s y := by
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨u,hu⟩ := ih
    let r := fun y ↦ ∏ j ∈ J, (1 - bump P j y)
    let f := fun x ↦ Bundle.β i.2 x * (Bundle.β i.2 x *
      (r (pr (P.lift i.1 x)) * s (P.lift i.1 x)))
    have hk : HasCompactSupport f := (Bundle.β_supported i.2).mul_right
    have hr : ContDiff ℝ ∞ (fun x ↦ r (pr (P.lift i.1 x))) :=
      contDiff_prod fun j _ ↦ contDiff_const.sub (P.smooth_bumps j i.1)
    have hd : ContDiff ℝ ∞ f := (Bundle.β_smooth i.2).mul
      ((Bundle.β_smooth i.2).mul (hr.mul (hs.2 i.1)))
    obtain ⟨v,hv⟩ := h i.1 f hk hd
    refine ⟨u+v,fun y ↦ ?_⟩
    rw [map_add,hu,hv,Finset.prod_insert hi]
    by_cases hy : pr y ∈ P.U i.1
    · have he := P.target i.1 _ hy
      have ht : P.factor i.1 y * s (P.lift i.1 (P.z i.1 (pr y))) = s y :=
        (hs.1 _ _ he.symm).symm
      simp only [Bundle.extend,hy,ite_true,f,he,show bump P i (pr y) = Bundle.β i.2 (P.z i.1 (pr y)) * Bundle.β i.2 (P.z i.1 (pr y)) by simp [bump,Bundle.cutoff,hy]]
      unfold r
      linear_combination (Bundle.β i.2 (P.z i.1 (pr y)))^2 *
        (∏ j ∈ J, (1 - bump P j (pr y))) * ht
    · simp [Bundle.extend,bump,Bundle.cutoff,hy]

theorem Realizes.contains (h : Realizes P ev) : P.Contains ev := by
  intro s hs hk
  obtain ⟨K,hK,h₀⟩ := hk
  let U := fun i ↦ interior {y | bump P i y = 1}
  have hc : K ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨i,hi⟩ := P.cover_bumps y
    refine Set.mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hi] with v hv
    have hm : v ∈ P.U i.1 := by
      by_contra hn
      simp [Bundle.cutoff,hn] at hv
    simp [Bundle.cutoff,hm] at hv
    simp [bump,Bundle.cutoff,hm,hv]
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_interior) hc
  obtain ⟨u,hu⟩ := h.finite hs J
  refine ⟨u,fun y ↦ ?_⟩
  rw [hu]
  by_cases hy : s y = 0
  · simp [hy]
  obtain ⟨i,hi,hU⟩ := Set.mem_iUnion₂.mp (hJ (h₀ y hy))
  have hb : bump P i (pr y) = 1 := interior_subset hU
  rw [Finset.prod_eq_zero hi (by rw [hb,sub_self]),sub_zero,one_mul]

end Packing
end BMSZ.Analysis.OpenCell.Induction
