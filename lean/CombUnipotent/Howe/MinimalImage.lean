import CombUnipotent.Howe.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A scalar identity at minimum nonzero image dimension

Consider a family of continuous operators admitting a nonzero
finite rank member. At a member of minimum positive rank a compression
can be scalarized by subtracting an eigenvalue. Only the indicated
closure operation on the family is used.
-/

noncomputable section
namespace BMSZ.Howe
open Module

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (M : Set (E →L[ℂ] E))

theorem minimum_image (h : ∃ T ∈ M, (∃ x, T x ≠ 0) ∧
    FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    ∃ T ∈ M, (∃ x, T x ≠ 0) ∧ FiniteDimensional ℂ (LinearMap.range T.toLinearMap) ∧
      ∀ R ∈ M, LinearMap.range R.toLinearMap < LinearMap.range T.toLinearMap →
        ∀ x, R x = 0 := by
  classical
  let p (n : ℕ) := ∃ T ∈ M, (∃ x, T x ≠ 0) ∧
    FiniteDimensional ℂ (LinearMap.range T.toLinearMap) ∧
    finrank ℂ (LinearMap.range T.toLinearMap) = n
  have he : ∃ n, p n := by
    obtain ⟨T,ht,hx,hf⟩ := h
    exact ⟨_,T,ht,hx,hf,rfl⟩
  obtain ⟨T,ht,hx,hf,hn⟩ := Nat.find_spec he
  refine ⟨T,ht,hx,hf,fun R hr hu x ↦ ?_⟩
  by_contra hne
  have k := Submodule.finiteDimensional_of_le hu.le
  exact (Nat.find_min he ((Submodule.finrank_lt_finrank_of_lt hu).trans_eq hn))
    ⟨R,hr,⟨x,hne⟩,k,rfl⟩

theorem compressed_scalar (T : E →L[ℂ] E)
    (hx : ∃ x, T x ≠ 0) (hf : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (hm : ∀ R ∈ M, LinearMap.range R.toLinearMap < LinearMap.range T.toLinearMap →
      ∀ x, R x = 0)
    (A : E →L[ℂ] E) (ha : ∀ c : ℂ, T.comp (A.comp T) - c • T ∈ M) :
    ∃ c : ℂ, ∀ x, T (A (T x)) = c • T x := by
  let R := LinearMap.range T.toLinearMap
  obtain ⟨x,hx⟩ := hx
  have : Nontrivial R :=
    ⟨T.toLinearMap.rangeRestrict x,0,fun e ↦ hx (congrArg Subtype.val e)⟩
  let F : R →ₗ[ℂ] R := T.toLinearMap.rangeRestrict.comp (A.toLinearMap.comp R.subtype)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue F
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  let G := F - c • (LinearMap.id : R →ₗ[ℂ] R)
  have hg : ¬Function.Surjective G := by
    intro hs
    apply hv.2
    apply LinearMap.injective_iff_surjective.mpr hs
    rw [map_zero]
    exact sub_eq_zero.mpr hv.apply_eq_smul
  let D := T.comp (A.comp T) - c • T
  have e (z : E) : (G (T.toLinearMap.rangeRestrict z)).val = D z := rfl
  have hd : LinearMap.range D.toLinearMap < R := by
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (G (T.toLinearMap.rangeRestrict z)).prop
    intro h
    apply hg
    intro y
    obtain ⟨z,hz⟩ := h y.prop
    exact ⟨T.toLinearMap.rangeRestrict z,Subtype.ext ((e z).trans hz)⟩
  exact ⟨c,fun z ↦ sub_eq_zero.mp (hm D (ha c) hd z)⟩

end BMSZ.Howe
