import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Detection, compact orbit spans and weak differentiation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal


theorem piece_nontrivial {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (S : Submodule ℂ V) (v : V) (hv : v ≠ 0) (hm : v ∈ S) :
    Nontrivial S := by exact ⟨⟨⟨v, hm⟩, 0, fun h => hv (congrArg (fun z : S => (z : V)) h)⟩⟩

theorem zero_from_real_bound {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (S : Submodule ℂ V) (L : V →L[ℂ] ℂ) (r : ℝ) (h : ∀ x ∈ S, (L x).re < r) :
    ∀ x ∈ S, L x = 0 := by
  intro x hx
  by_contra hn
  have hmem := S.smul_mem ((r : ℂ) / L x) hx
  have hlt := h _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hlt
  simpa using hlt

end BMSZ.Theory.Paper.JAMS.Minimal
