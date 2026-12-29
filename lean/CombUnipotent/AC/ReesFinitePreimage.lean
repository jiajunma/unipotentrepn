import CombUnipotent.AC.Filtration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Finite preimages over a finite-dimensional kernel
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem controlled_preimage (U : Submodule ℂ X) [FiniteDimensional ℂ U]
    (W : Submodule ℂ (X ⧸ U)) [FiniteDimensional ℂ W] :
  FiniteDimensional ℂ (W.comap U.mkQ) := by
  have hex : ∃ j : (X ⧸ U) →ₗ[ℂ] X, U.mkQ.comp j = LinearMap.id := by
    apply LinearMap.exists_rightInverse_of_surjective
    exact LinearMap.range_eq_top.mpr U.mkQ_surjective
  obtain ⟨j, hj⟩ := hex
  let f : W →ₗ[ℂ] X := j.comp W.subtype
  have : FiniteDimensional ℂ (LinearMap.range f) :=
    LinearMap.finiteDimensional_range f
  have hle : W.comap U.mkQ ≤ U ⊔ f.range := by
    intro x hx
    have hxW : U.mkQ x ∈ W := hx
    have hfix : U.mkQ (j (U.mkQ x)) = U.mkQ x := by
      have h := DFunLike.congr_fun hj (U.mkQ x)
      simpa using h
    have h1 : x - j (U.mkQ x) ∈ U := by
      have hker : U.mkQ (x - j (U.mkQ x)) = 0 := by
        rw [map_sub, hfix, sub_self]
      have hmem : x - j (U.mkQ x) ∈ LinearMap.ker U.mkQ := hker
      rwa [Submodule.ker_mkQ] at hmem
    have h2 : j (U.mkQ x) ∈ f.range := ⟨⟨U.mkQ x, hxW⟩, rfl⟩
    have hsum : (x - j (U.mkQ x)) + j (U.mkQ x) = x := by simp
    rw [← hsum]
    exact Submodule.add_mem_sup h1 h2
  exact Submodule.finiteDimensional_of_le hle

end BMSZ.AC.Rees
