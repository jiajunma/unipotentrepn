import CombUnipotent.Howe.TraceForward
import CombUnipotent.Howe.TracePatching

/-! # Detection of a nonzero functional on forward Fourier tests -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}

theorem forward_witness (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) (hc : Continuous M)
    (h : M ≠ 0) :
    ∃ ξ : Box n, ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box n, ℂ),
      HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ M (raw n ψ) ≠ 0 := by
  let e := (raw n).trans (raw n)
  let N := M.comp e.toLinearEquiv.toLinearMap
  have he : N ≠ 0 := by
    intro hn
    apply h
    apply LinearMap.ext
    intro φ
    obtain ⟨u,rfl⟩ := e.surjective φ
    exact DFunLike.congr_fun hn u
  obtain ⟨ξ,hξ⟩ := spectrum_nonempty N (hc.comp e.continuous) he
  refine ⟨ξ,fun U hu ↦ ?_⟩
  obtain ⟨φ,hφ,hs,hne⟩ := hξ U hu
  exact ⟨raw n φ,hφ,hs,hne⟩

end BMSZ.Howe.Scale
