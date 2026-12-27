import CombUnipotent.Analysis.OpenCellCompactHaarScale

/-! # A Haar-dominated box on a compact matrix group with finite kernel -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open scoped Pointwise
open ContinuousLinearMap
variable {K W E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* (W →L[ℝ] W)} {n : ℕ}


variable [T2Space K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K)
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant]

theorem chart (V : Submodule ℝ (W →L[ℝ] W))
    (T : K →* (W →L[ℝ] W)) (hc : IsProperMap T) (hk : {g | T g = 1}.Finite)
    (hr : ∀ᶠ g in 𝓝 1, Cayley.read (T g) ∈ V)
    (he : ∀ X ∈ V, ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range T) :
    Chart ν {d | Direction d} := by
  let n := Module.finrank ℝ V
  obtain ⟨d,hd,⟨S⟩⟩ := frame V T hc hk hr he
  obtain ⟨s,hs,C,hC,h⟩ := domination volume ν S hc.continuous
    (cont d hd) (zero d hd) (smooth hc.continuous d hd)
  obtain ⟨r,hr,hrs⟩ := shrink s hs
  obtain ⟨ps,hps⟩ := product_box d hd r
  refine ⟨ps,(r ^ Module.finrank ℝ (Fin n → ℝ))⁻¹ * C,by positivity,?_⟩
  intro f hf
  rw [hps]
  simp only [one_mul]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun x ↦ f (word d x)) (cube n) hr,
    smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h (r • cube n) hrs
    (isCompact_Icc.smul r) f hf) (by positivity)

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
