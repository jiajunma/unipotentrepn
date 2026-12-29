import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Local finiteness under a varying linear map
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G X : Type} [AddCommGroup X] [Module ℂ X]

theorem finite_varying {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (f : G → X)
    (h : ∃ n : ℕ, ∃ e : Fin n → X, ∃ L : Fin n → Dual ℂ X, ∀ g, f g = ∑ i, L i (f g) • e i)
    (d : G → X →ₗ[ℂ] Y)
    (hd : ∀ x, ∃ S : Submodule ℂ Y, FiniteDimensional ℂ S ∧ ∀ g, d g x ∈ S) :
  ∃ S : Submodule ℂ Y, FiniteDimensional ℂ S ∧ ∀ g, d g (f g) ∈ S := by
  rcases h with ⟨n, e, L, hfg⟩
  choose U hU hmem using fun i ↦ hd (e i)
  refine ⟨⨆ i, U i, ?_, ?_⟩
  · exact Module.Finite.of_fg
      (Submodule.fg_iSup U (fun i ↦ Module.Finite.iff_fg.mp (hU i)))
  · intro g
    rw [hfg g]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem _ _ ((le_iSup U i) (hmem i g))

end BMSZ.AC.Rees
