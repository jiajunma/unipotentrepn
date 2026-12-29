import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! # The parameter ideal kills the intersection term
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M] (σ : A →+* R) (s t : End A M)

theorem kernel_of_parameters (u v : A) (hu : ∀ x : M, s x = u • x) (hv : ∀ x : M, t x = v • x) (hk : ∀ a : A, σ a = 0 → ∃ b c : A, a = b * u + c * v) :
  ∀ a : A, σ a = 0 → ∃ b c : A, ∀ x : M, a • x = b • s x + c • t x := by
  intro a ha
  obtain ⟨b, c, hbc⟩ := hk a ha
  refine ⟨b, c, fun x => ?_⟩
  rw [hbc, hu x, hv x, add_smul, mul_smul, mul_smul]

theorem intersection_relation (h : Commute s t) (hk : ∀ a : A, σ a = 0 → ∃ b c : A, ∀ x : M, a • x = b • s x + c • t x) :
  ∀ a : A, σ a = 0 → ∀ x : M, x ∈ s.range ⊓ t.range → a • x ∈ (s * t).range := by
  intro a ha x hx
  obtain ⟨hxs, hxt⟩ := hx
  obtain ⟨u, hu⟩ := hxs
  obtain ⟨v, hv⟩ := hxt
  obtain ⟨b, c, hbc⟩ := hk a ha
  have hcomm : s (t u) = t (s u) := DFunLike.congr_fun h u
  have h1 : b • s x ∈ (s * t).range := by
    refine ⟨b • v, ?_⟩
    change s (t (b • v)) = b • s x
    simp only [map_smul]
    rw [hv]
  have h2 : c • t x ∈ (s * t).range := by
    refine ⟨c • u, ?_⟩
    change s (t (c • u)) = c • t x
    simp only [map_smul]
    rw [hcomm, hu]
  rw [hbc x]
  exact Submodule.add_mem _ h1 h2

end BMSZ.AC.Rees
