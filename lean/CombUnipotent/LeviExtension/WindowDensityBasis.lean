import CombUnipotent.LeviExtension.WindowDensityIsolate
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Finite basis-image windows isolate a scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [∀ i, IsSimpleModule A (V i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)

/-- Finite basis-image windows isolate a scalar. -/
theorem window_density_basis
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j)) (j : ι) :
    ∃ a : A, (∀ k, a • b j ((Module.finBasis ℂ (E j)) k) = b j ((Module.finBasis ℂ (E j)) k)) ∧ ∀ i : ι, i ≠ j → ∀ k, a • b i ((Module.finBasis ℂ (E i)) k) = 0 := by
  classical
  obtain ⟨a, ha, ha0⟩ := window_density_isolate h
    (fun i ↦ Finset.univ.image (fun k ↦ b i ((Module.finBasis ℂ (E i)) k))) j
  refine ⟨a, ?_, ?_⟩
  · intro k
    exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro i hi k
    exact ha0 i hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

end BMSZ.Theory.LeviExtension.CompactBase
