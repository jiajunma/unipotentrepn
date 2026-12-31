import CombUnipotent.LeviExtension.WindowDensityProjection
import CombUnipotent.LeviExtension.WindowDensitySingle
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Finite window density gives one common scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- Finite window density gives one common scalar. -/
theorem window_density_action (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j)) (S : ∀ i, Finset (V i)) (j : ι) : ∃ a : A, ∀ i : ι, ∀ v ∈ S i, a • (Pi.single i v : ∀ k, V k) = Pi.single j ((Pi.single i v : ∀ k, V k) j) := by
  classical
  obtain ⟨a, ha⟩ :=
    window_density_projection h
      (Finset.univ.biUnion (fun k ↦ (S k).image (fun u ↦ (Pi.single k u : ∀ l, V l)))) j
  refine ⟨a, ?_⟩
  intro i v hv
  exact ha _ (window_density_single S i v hv)

end BMSZ.Theory.LeviExtension.CompactBase
