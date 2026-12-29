import CombUnipotent.AC.SectionBounds
import Mathlib.Analysis.Complex.Basic

/-! # A lower cutoff for the supports of the finite generators
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ BMSZ.AC BMSZ.AC.Filtered Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem laurent_bounds {Y : Type} (T : Finset Y) (j : Y → ℤ → X)
    (hf : ∀ x ∈ T, (Function.support (j x)).Finite) :
  ∃ b : ℤ, ∀ x ∈ T, ∀ i ≤ b, j x i = 0 := by
  classical
  have hS : (⋃ x ∈ (↑T : Set Y), Function.support (j x)).Finite :=
    Set.Finite.biUnion T.finite_toSet (fun x hx => hf x (by simpa using hx))
  obtain ⟨c, hc⟩ := hS.bddBelow
  refine ⟨c - 1, fun x hx i hi => ?_⟩
  by_contra hne
  have hiS : i ∈ ⋃ x ∈ (↑T : Set Y), Function.support (j x) :=
    Set.mem_biUnion (x := x) (by simpa using hx) (Function.mem_support.mpr hne)
  have hle : c ≤ i := hc hiS
  omega

end BMSZ.AC.Rees
