import CombUnipotent.Homogeneous.Denominators

/-! # Evaluating polynomial sections with rational coefficients -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]
variable {X : Type*} (φ : X → B →ₐ[K] L)

/-- A polynomial vector evaluated at every lift. -/
def values (b : ι → B) : X → ι → L := fun x i ↦ φ x (b i)

/-- Evaluate a finite family of polynomial vectors with coefficients in L. -/
def mixture [Fintype μ] (b : μ → ι → B) : (μ → L) →ₗ[L] X → ι → L where
  toFun c := ∑ j, c j • values φ (b j)
  map_add' c d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

theorem mixture_apply [Fintype μ] (b : μ → ι → B) (c : μ → L) (x : X) (i : ι) :
    mixture φ b c x i = ∑ j, c j * φ x (b j i) := by
  change (∑ j, c j • values φ (b j)) x i = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,values]

variable (π : A →ₐ[K] B) (hφ : ∀ x, Above π (φ x)) (p : PrimeSpectrum A)
  [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]

include hφ in
/-- A single nonzero scalar, independent of the lift, clears a rational
combination of vectors to one polynomial vector over the original algebra. -/
theorem clear_section [Fintype μ] (b : μ → ι → B) (c : μ → p.asIdeal.ResidueField) :
    ∃ (a : L) (u : ι → B), a ≠ 0 ∧ values φ u =
      a • mixture φ b (fun j ↦ algebraMap p.asIdeal.ResidueField L (c j)) := by
  obtain ⟨a,ha,v,hv⟩ := clear_coordinates p c
  refine ⟨algebraMap A L a,fun i ↦ ∑ j, π (v j) * b j i,generic_ne p ha,?_⟩
  funext x i
  simp only [values,map_sum,map_mul,Pi.smul_apply,smul_eq_mul,mixture_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hφ x (v j),IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L,hv,map_mul,
    IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L,mul_assoc]

end BMSZ.Homogeneous
