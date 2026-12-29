import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Clearing denominators in a pair of kernel tests -/

noncomputable section

namespace BMSZ.AC.Graph
open TensorProduct
open scoped TensorProduct Classical

variable {A U V W : Type} [CommRing A] [AddCommGroup U] [Module A U]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

/-- No finiteness or common bound on the exponents is required. -/
theorem away_zero (q : A) (u : U) :
    (1 : Localization.Away q) ⊗ₜ[A] u = 0 ↔ ∃ n : ℕ, q ^ n • u = 0 := by
  let T := TensorProduct.mk A (Localization.Away q) U 1
  change T u = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers q) T]
  constructor
  · rintro ⟨⟨_,n,rfl⟩,hn⟩
    exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨⟨_,n,rfl⟩,hn⟩

theorem away_imp (q : A) (g : U →ₗ[A] V) (p : U →ₗ[A] W)
    (h : ∀ u, g u = 0 → ∃ n : ℕ, q ^ n • p u = 0)
    (z : Localization.Away q ⊗[A] U) (hz : g.lTensor (Localization.Away q) z = 0) :
    p.lTensor (Localization.Away q) z = 0 := by
  let B := Localization.Away q
  obtain ⟨⟨u,s⟩,hs : s • z = (1 : B) ⊗ₜ[A] u⟩ :=
    IsLocalizedModule.surj (Submonoid.powers q) (TensorProduct.mk A B U 1) z
  have hu : (1 : B) ⊗ₜ[A] g u = 0 := by
    rw [← LinearMap.lTensor_tmul,← hs,Submonoid.smul_def,map_smul,hz,smul_zero]
  obtain ⟨n,hn⟩ := (away_zero q _).mp hu
  obtain ⟨m,hm⟩ := h (q ^ n • u) (by rw [map_smul,hn])
  apply IsLocalizedModule.smul_injective (TensorProduct.mk A B W 1) s
  change s • p.lTensor B z = s • (0 : B ⊗[A] W)
  rw [smul_zero,Submonoid.smul_def,← map_smul,← Submonoid.smul_def,hs,LinearMap.lTensor_tmul]
  apply (away_zero q _).mpr
  rw [map_smul] at hm
  exact ⟨m + n,by rw [pow_add,mul_smul,hm]⟩

/-- Exactness after localization follows from elementwise torsion on homology. -/
theorem away_exact (q : A) (f : W →ₗ[A] U) (g : U →ₗ[A] V)
    (hg : ∀ w, g (f w) = 0)
    (h : ∀ u, g u = 0 → ∃ n : ℕ, q ^ n • u ∈ LinearMap.range f) :
    Function.Exact (f.lTensor (Localization.Away q)) (g.lTensor (Localization.Away q)) := by
  intro z
  constructor
  · intro hz
    apply (Module.Flat.lTensor_exact (Localization.Away q)
      (LinearMap.exact_map_mkQ_range f) z).mp
    refine away_imp q g _ (fun u hu ↦ ?_) z hz
    obtain ⟨n,hn⟩ := h u hu
    refine ⟨n,?_⟩
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hn
  · rintro ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]
    | tmul => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,hg,tmul_zero]

end BMSZ.AC.Graph
