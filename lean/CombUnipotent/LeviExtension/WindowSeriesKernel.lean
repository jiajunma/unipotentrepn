import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Every element of the range of i lies in the kernel of q -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)

/-- Every element of the range of i lies in the kernel of q. -/
theorem window_series_kernel (he : LinearMap.ker q = LinearMap.range i) : ∀ u : U, q (i u) = 0 := by
  intro u
  rw [← LinearMap.mem_ker, he]
  exact ⟨u, rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
