import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The single-function vector belongs to the indexed union through its own index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- The single-function vector belongs to the indexed union through its own index. -/
theorem window_density_single (S : ∀ i, Finset (V i)) (i : ι) (v : V i) (hv : v ∈ S i) :
    Pi.single i v ∈ Finset.univ.biUnion (fun k ↦ (S k).image (fun u ↦ (Pi.single k u : ∀ l, V l))) := by
  classical
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
