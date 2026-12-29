import CombUnipotent.Homogeneous.PolynomialFrame

/-! # Polynomial bases for a matrix cocycle over the generic point -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]
variable {X : Type*} (φ : X → B →ₐ[K] L)
variable (π : A →ₐ[K] B) (hφ : ∀ x, Above π (φ x)) (p : PrimeSpectrum A)
  [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [IsGalois p.asIdeal.ResidueField L]
variable [Fintype ι] [DecidableEq ι] (D : X → X → Matrix ι ι L)

/-- An evaluated polynomial in the two sets of coordinates, column by
column. The number of products can depend on the column. -/
def SeparatedColumns : Prop :=
  ∀ j, ∃ (m : ℕ) (b : Fin m → ι → B) (c : Fin m → B),
    ∀ y : X, mixture φ b (fun k ↦ φ y (c k)) = fun x ↦ (D x y).col j

/-- The conjugates of the chosen lift must still be among our lifts. -/
def ClosedLifts : Prop :=
  ∀ (y : X) (σ : L ≃ₐ[p.asIdeal.ResidueField] L), ∃ z, ∀ b, φ z b = σ (φ y b)

include hφ in
theorem generic_span (hc : ClosedLifts φ p) (hd : FibreCocycle D)
    (he : SeparatedColumns φ D) (z : X) :
    Submodule.span L (sectionValues φ D z) = ⊤ := by
  let W := Submodule.span L (sectionValues φ D z)
  apply top_unique
  rw [← (Pi.basisFun L ι).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨m,b,c,h⟩ := he j
  have hr (σ : L ≃ₐ[p.asIdeal.ResidueField] L) :
      mixture φ b (fun k ↦ σ (φ z (c k))) ∈ compatible D := by
    obtain ⟨y,hy⟩ := hc z σ
    simp_rw [← hy,h y]
    exact hd.column _ _
  have ht := section_test φ π hφ p b _ (compatible D) (W.comap (LinearMap.proj z)) hr
    (fun u hu ↦ Submodule.subset_span ⟨u,hu,rfl⟩)
  change mixture φ b (fun k ↦ φ z (c k)) z ∈ W at ht
  rw [h z] at ht
  exact (hd.diagonal z j) ▸ (show (D z z).col j ∈ W from ht)

include hφ in
/-- One matrix with entries in the original algebra simultaneously
trivializes the cocycle at every geometric lift over the generic point. -/
theorem generic_frame (hc : ClosedLifts φ p) (hd : FibreCocycle D)
    (he : SeparatedColumns φ D) (z : X) :
    ∃ U : Matrix ι ι B, (∀ x y, D x y * U.map (φ y) = U.map (φ x)) ∧
      ∀ x, (U.map (φ x)).det ≠ 0 :=
  frame_from_span φ D hd z (generic_span φ π hφ p D hc hd he z)

end BMSZ.Homogeneous
