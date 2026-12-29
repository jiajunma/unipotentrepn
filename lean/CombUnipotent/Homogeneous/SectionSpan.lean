import CombUnipotent.Homogeneous.MixedSections

/-! # Testing linear conditions on polynomial sections -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]
variable {X : Type*} (φ : X → B →ₐ[K] L)
variable (π : A →ₐ[K] B) (hφ : ∀ x, Above π (φ x)) (p : PrimeSpectrum A)
  [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [IsGalois p.asIdeal.ResidueField L]

include hφ in
/-- The conjugates of the combination satisfy the constraints in P.
Test any additional linear condition W on polynomial sections alone. -/
theorem section_test [Fintype μ] (b : μ → ι → B) (c : μ → L) (P W : Submodule L (X → ι → L))
    (hP : ∀ σ : L ≃ₐ[p.asIdeal.ResidueField] L, mixture φ b (fun j ↦ σ (c j)) ∈ P)
    (hW : ∀ u : ι → B, values φ u ∈ P → values φ u ∈ W) :
    mixture φ b c ∈ W := by
  have hc : c ∈ conjugateCore p.asIdeal.ResidueField (P.comap (mixture φ b)) := hP
  apply rational_test hc (W.comap (mixture φ b))
  intro d hd
  rw [Submodule.mem_comap] at hd ⊢
  obtain ⟨a,u,ha,hu⟩ := clear_section φ π hφ p b d
  have hs := W.smul_mem a⁻¹ (hW u (hu.symm ▸ P.smul_mem a hd))
  rwa [hu,inv_smul_smul₀ ha] at hs

include hφ in
/-- A linear system that holds for all the conjugates admits polynomial
solutions spanning each such finite combination over the splitting field. -/
theorem section_span [Fintype μ] (b : μ → ι → B) (c : μ → L) (P : Submodule L (X → ι → L))
    (hP : ∀ σ : L ≃ₐ[p.asIdeal.ResidueField] L, mixture φ b (fun j ↦ σ (c j)) ∈ P) :
    mixture φ b c ∈ Submodule.span L {v | v ∈ P ∧ ∃ u : ι → B, values φ u = v} :=
  section_test φ π hφ p b c P _ hP (fun u h ↦ Submodule.subset_span ⟨h,u,rfl⟩)

end BMSZ.Homogeneous
