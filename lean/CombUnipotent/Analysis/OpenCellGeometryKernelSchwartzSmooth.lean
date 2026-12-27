import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzRecover

/-! # Smoothness on the ambient group from ordinary bundle charts -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H I Y₀ V : Type*} [Group H] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {P : Bundle pr I V}
variable {D T : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {B : H →* (D →L[ℝ] D)}
  {J : Type*} {q : J → T → H}

/-- Smooth coordinate changes, measured on a family of parametrizations of H. -/
structure SmoothCharts (P : Bundle pr I V) (B : H →* (D →L[ℝ] D))
    (q : J → T → H) : Prop where
  lift : ∀ i, ContDiff ℝ ∞ (graph B ∘ P.lift i)
  base : ∀ j, Continuous (pr ∘ q j)
  matrix : ∀ j, ContDiff ℝ ∞ (graph B ∘ q j)
  coordinate : ∀ i j z, pr (q j z) ∈ P.U i →
    ContDiffAt ℝ ∞ (fun x ↦ P.z i (pr (q j x))) z
  character : ∀ i j z, pr (q j z) ∈ P.U i →
    ContDiffAt ℝ ∞ (P.factor i ∘ q j) z

variable {Λ : Type*} [Fintype Λ] (e : OrthonormalBasis Λ ℝ D)

omit [T2Space Y₀] in
theorem SmoothCharts.radial_at (C : SmoothCharts P B q) (i : I) (j : J)
    (z : T) (hz : pr (q j z) ∈ P.U i) :
    ContDiffAt ℝ ∞ (fun x ↦ radial e B (coord P i (q j x))) z := by
  have hd := (C.lift i).contDiffAt.comp z (C.coordinate i j z hz)
  have hu := (C.matrix j).contDiffAt (x := z)
  simp only [radial,coord,mul_inv_rev,inv_inv,map_mul]
  exact ((smooth_radius e).contDiffAt.comp z (hu.fst.mul hd.snd)).add
    ((smooth_radius e).contDiffAt.comp z (hd.fst.mul hu.snd))

theorem SmoothCharts.patch (C : SmoothCharts P B q) (i : I) {b : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ b) {f : V → ℂ} (hf : HasCompactSupport f) (hd : ContDiff ℝ ∞ f)
    (j : J) : ContDiff ℝ ∞ (Packing.patch P i (radial e B) b f ∘ q j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : pr (q j z) ∈ P.U i
  · have h := (hb.contDiffAt.comp z (C.radial_at e i j z hz)).mul
      ((C.character i j z hz).mul (hd.contDiffAt.comp z (C.coordinate i j z hz)))
    apply h.congr_of_eventuallyEq
    filter_upwards [(C.base j).continuousAt ((P.isOpen i).mem_nhds hz)] with x hx
    change pr (q j x) ∈ P.U i at hx
    simp [Packing.patch,Bundle.extend,hx]
  · let K := (pr ∘ P.lift i) '' tsupport f
    have hk : IsClosed K := ((show IsCompact (tsupport f) from hf).image (P.projection i)).isClosed
    have hn : pr (q j z) ∉ K := by
      rintro ⟨x,_,hx⟩
      exact hz (hx ▸ P.source i x)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(C.base j).continuousAt (hk.isOpen_compl.mem_nhds hn)] with x hx
    by_cases h : pr (q j x) ∈ P.U i
    · have h₀ : f (P.z i (pr (q j x))) = 0 := by
        by_contra hm
        exact hx ⟨_,subset_tsupport _ hm,P.target i _ h⟩
      simp [Packing.patch,Bundle.extend,h,h₀]
    · simp [Packing.patch,Bundle.extend,h]

end Packing
end BMSZ.Analysis.OpenCell.Induction
