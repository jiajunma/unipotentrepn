import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Expansion of a locally finite function in extended coordinates
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G X : Type} [AddCommGroup X] [Module ℂ X]

theorem finite_expansion (f : G → X)
    (hf : ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ ∀ g, f g ∈ S) :
  ∃ n : ℕ, ∃ e : Fin n → X, ∃ L : Fin n → Dual ℂ X, ∀ g, f g = ∑ i, L i (f g) • e i := by
  obtain ⟨S, hS, hmem⟩ := hf
  letI : FiniteDimensional ℂ S := hS
  let b := Module.finBasis ℂ S
  choose L hL using fun i ↦ (b.coord i).exists_extend (p := S)
  refine ⟨Module.finrank ℂ S, fun i => (b i : X), L, ?_⟩
  intro g
  let y : S := ⟨f g,hmem g⟩
  have he (i) : L i (S.subtype y) = b.repr y i := DFunLike.congr_fun (hL i) y
  change S.subtype y = ∑ i, L i (S.subtype y) • S.subtype (b i)
  simp only [he,← S.subtype.map_smul,← map_sum,b.sum_repr]

end BMSZ.AC.Rees
