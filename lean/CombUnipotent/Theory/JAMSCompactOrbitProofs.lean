import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Detection, compact orbit spans and weak differentiation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal


theorem orbit_in_span {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {K : Type}
    [Group K] (σ : K → V →L[ℂ] V) (v : V) (h : σ 1 v = v) :
    v ∈ (Submodule.span ℂ (Set.range fun k ↦ σ k v)) := by
  exact Submodule.subset_span ⟨(1 : K), h⟩

theorem span_stable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {K : Type}
    [Group K] (σ : K → V →L[ℂ] V) (v : V) (h : ∀ k l, σ (k * l) v = σ k (σ l v)) (k : K) :
    ∀ x ∈ (Submodule.span ℂ (Set.range fun k ↦ σ k v)), σ k x ∈ (Submodule.span ℂ (Set.range fun k ↦ σ k v)) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    exact Submodule.subset_span ⟨k * l, h k l⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ a ih

theorem separate_finite_piece {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [LocallyConvexSpace ℝ V] [T2Space V] (S : Submodule ℂ V) [FiniteDimensional ℂ S] (x : V)
    (h : x ∉ S) :
    ∃ (L : V →L[ℂ] ℂ) (r : ℝ), (∀ y ∈ S, (L y).re < r) ∧ r < (L x).re := by
  exact RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex S.isClosed_of_finiteDimensional h

end BMSZ.Theory.Paper.JAMS.Minimal
