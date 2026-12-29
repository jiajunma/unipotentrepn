import CombUnipotent.Howe.TraceSpectrum
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# The distributional support in frequency space

Identify the local test criterion with the support of the transformed
functional. Continuity is only needed to pass from compact frequency
tests to arbitrary Schwartz functions.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}

def onFrequencies (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ :=
  M.comp (raw n).symm.toLinearEquiv.toLinearMap

theorem on_raw (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) (φ : 𝓢(Box n, ℂ)) :
    onFrequencies M (raw n φ) = M φ :=
  congrArg M ((raw n).symm_apply_apply _)

theorem spectrum_eq (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) :
    localSpectrum M = Distribution.dsupport (onFrequencies M) := by
  ext ξ
  rw [Distribution.mem_dsupport_iff_forall_exists_ne]
  constructor
  · intro h U hξ ho
    obtain ⟨φ,_,hs,he⟩ := h U (ho.mem_nhds hξ)
    exact ⟨raw n φ,hs,by rwa [on_raw]⟩
  intro h U hu
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds ξ
  obtain ⟨v,hv,hne⟩ := h (interior (K ∩ U))
    (mem_interior_iff_mem_nhds.mpr (inter_mem hx hu)) isOpen_interior
  have hs := hv.trans interior_subset
  have hc : HasCompactSupport v :=
    hK.of_isClosed_subset (isClosed_tsupport v) (hs.trans Set.inter_subset_left)
  refine ⟨(raw n).symm v,?_,?_,hne⟩
  · rwa [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hs.trans Set.inter_subset_right

theorem compact_frequency_witness (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) (hc : Continuous M)
    (h : M ≠ 0) : ∃ φ : 𝓢(Box n, ℂ), HasCompactSupport φ ∧ onFrequencies M φ ≠ 0 := by
  by_contra! he
  have hu : Continuous (onFrequencies M) := hc.comp (raw n).symm.continuous
  have hz : ∀ u : 𝓢(Box n, ℂ), onFrequencies M u = 0 := by
    intro u
    have hs : {u : 𝓢(Box n, ℂ) | HasCompactSupport u} ⊆ {u | onFrequencies M u = 0} :=
      fun v hv ↦ he v hv
    exact closure_minimal hs (isClosed_eq hu continuous_const)
      (SchwartzMap.dense_hasCompactSupport u)
  apply h
  exact LinearMap.ext fun φ ↦ (on_raw M φ).symm.trans (hz _)

end BMSZ.Howe.Scale
