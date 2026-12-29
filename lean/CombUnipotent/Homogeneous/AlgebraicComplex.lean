import CombUnipotent.Homogeneous.AlgebraicEquivalence

/-! # The bundle equivalence with complex coefficients and the monoid of actual classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

variable (q : OrbitFamily U r C)

open scoped TensorProduct

def fibreComplex : Classes (algebraic U r C) ≃ₗ[ℂ] Classes (Stabilizer.bundles U r) :=
  LinearEquiv.baseChange ℤ ℂ _ _ (fibreLinear q)

theorem fibreComplex_tmul (a : ℂ) (x : (algebraic U r C).K) :
    fibreComplex q (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] fibreOrder q x :=
  LinearEquiv.baseChange_tmul _ _ _ _ (e := fibreLinear q) _ _

theorem fibreComplex_actual (x : Classes (algebraic U r C)) :
    fibreComplex q x ∈ actual (Stabilizer.bundles U r) ↔ x ∈ actual (algebraic U r C) := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,rfl⟩ := (fibreOrder q).surjective y
    exact ⟨z,(fibreOrder_positive q _).mp hy,
      (fibreComplex q).injective ((fibreComplex_tmul q _ z).trans he)⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(fibreOrder_positive q y).mpr hy,(fibreComplex_tmul q _ _).symm⟩

theorem fibreComplex_rank (x : Classes (algebraic U r C)) :
    complexRank (Stabilizer.bundles U r) (fibreComplex q x) = complexRank (algebraic U r C) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => rw [fibreComplex_tmul,complexRank,complexRank,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,fibreOrder_rank]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]

def algebraicComplex : Classes (algebraic U r C) ≃ₗ[ℂ] Classes (descent U r) :=
  (fibreComplex q).trans (complexEquiv U r).symm

theorem algebraicComplex_triangle (x : Classes (algebraic U r C)) :
    complexEquiv U r (algebraicComplex q x) = fibreComplex q x :=
  (complexEquiv U r).apply_symm_apply _

theorem algebraicComplex_tmul (a : ℂ) (x : (algebraic U r C).K) :
    algebraicComplex q (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] algebraicEquiv q x := by
  apply (complexEquiv U r).injective
  rw [algebraicComplex_triangle,complex_pure,fibreComplex_tmul,algebraic_triangle]

theorem algebraicComplex_actual (x : Classes (algebraic U r C)) :
    algebraicComplex q x ∈ actual (descent U r) ↔ x ∈ actual (algebraic U r C) := by
  rw [← actual_iff,algebraicComplex_triangle,fibreComplex_actual]

theorem algebraicComplex_rank (x : Classes (algebraic U r C)) :
    complexRank (descent U r) (algebraicComplex q x) = complexRank (algebraic U r C) x := by
  rw [← complex_weak,algebraicComplex_triangle,fibreComplex_rank]

end BMSZ.Homogeneous
