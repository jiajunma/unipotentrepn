import CombUnipotent.Analysis.OpenCellCompactOrbitDet

/-! # A positive zero set for a finite compact coefficient contains an open coset -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped Pointwise
namespace ZeroSet
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K}
  {f : K → ℂ} {V : Submodule ℂ (K → ℂ)}

def zeros (V : Submodule ℂ (K → ℂ)) : Set K := {x | ∀ g ∈ V, g x⁻¹ = 0}

omit [TopologicalSpace K] [IsTopologicalGroup K] [BorelSpace K] [MeasurableSpace K] in
theorem initial (f : K → ℂ) : zeros (ℂ ∙ f) = {x | f x⁻¹ = 0} := by
  ext x
  exact ⟨fun h ↦ h f (Submodule.mem_span_singleton_self _),
    fun h g hg ↦ by
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hg
      change f x⁻¹ = 0 at h
      simp [h]⟩

omit [BorelSpace K] [MeasurableSpace K] in
theorem closed (hf : Continuous f) (hv : V ≤ Kernels.span f) : IsClosed (zeros V) := by
  have hc (g) (hg : g ∈ Kernels.span f) : Continuous g := by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a,rfl⟩ := h
      exact hf.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ u v => exact u.add v
    | smul _ _ _ u => exact continuous_const.smul u
  rw [show zeros V = ⋂ g : V, {x | g.val x⁻¹ = 0} from by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h g ↦ h _ g.prop,fun h g hg ↦ h ⟨g,hg⟩⟩]
  exact isClosed_iInter fun g ↦
    isClosed_eq ((hc _ (hv g.prop)).comp continuous_inv) continuous_const

omit [TopologicalSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem maximal (hf : FiniteKernel f) (hn : dk {x | f x⁻¹ = 0} ≠ 0) :
    ∃ V : Submodule ℂ (K → ℂ), f ∈ V ∧ V ≤ Kernels.span f ∧ dk (zeros V) ≠ 0 ∧
      ∀ W, V ≤ W → W ≤ Kernels.span f → dk (zeros W) ≠ 0 → W = V := by
  have : FiniteDimensional ℂ (Kernels.span f) := hf
  let P := fun n ↦ ∃ V : Submodule ℂ (K → ℂ), f ∈ V ∧ V ≤ Kernels.span f ∧
    dk (zeros V) ≠ 0 ∧ Module.finrank ℂ V = n
  have h : ℂ ∙ f ≤ Kernels.span f :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using Kernels.translate f 1))
  obtain ⟨V,hf,hv,hn,hd⟩ := Nat.findGreatest_spec (P := P) (Submodule.finrank_mono h)
    ⟨_,Submodule.mem_span_singleton_self _,h,by rw [initial]; exact hn,rfl⟩
  refine ⟨V,hf,hv,hn,fun W hw hv' hn' ↦ ?_⟩
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hv'
  exact (Submodule.eq_of_le_of_finrank_le hw (hd.symm ▸
    Nat.le_findGreatest (P := P) (Submodule.finrank_mono hv') ⟨W,hw hf,hv',hn',rfl⟩)).symm

omit [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
theorem translate (hv : V ≤ Kernels.span f) (g) (hg : g ∈ V) (t : K) :
    (fun x ↦ g (x*t)) ∈ Kernels.span f := by
  replace hg := hv hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨a,rfl⟩ := h
    simpa only [mul_assoc] using Kernels.translate f (t*a)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ u v => exact Submodule.add_mem _ u v
  | smul a _ _ u => exact Submodule.smul_mem _ a u

end ZeroSet

end Compact
end BMSZ.Analysis.OpenCell
