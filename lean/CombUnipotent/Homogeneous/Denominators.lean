import CombUnipotent.Homogeneous.GenericOpen
import CombUnipotent.Homogeneous.ConjugateSpan

/-! # One denominator for a vector over the field of a component -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]

/-- Clear all the denominators in the fraction field of the quotient
and lift the numerators to the original ring. -/
theorem clear_coordinates (p : PrimeSpectrum A) [Finite μ] (v : μ → p.asIdeal.ResidueField) :
    ∃ a ∉ p.asIdeal, ∃ u : μ → A,
      ∀ i, algebraMap A p.asIdeal.ResidueField (u i) =
        algebraMap A p.asIdeal.ResidueField a * v i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (A ⧸ p.asIdeal)) v
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b.val
  refine ⟨a,fun h ↦ nonZeroDivisors.ne_zero b.property
    (ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)),?_⟩
  have h (i) : ∃ t : A, algebraMap A p.asIdeal.ResidueField t =
      algebraMap A p.asIdeal.ResidueField a * v i := by
    obtain ⟨c,hc⟩ := hb i
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨t,?_⟩
    rw [← Ideal.algebraMap_quotient_residueField_mk,ht,
      ← Ideal.algebraMap_quotient_residueField_mk,ha]
    exact hc.trans (Algebra.smul_def _ _)
  exact Classical.axiomOfChoice h

/-- The denominator remains nonzero in every extension of the generic field. -/
theorem generic_ne (p : PrimeSpectrum A) [Algebra p.asIdeal.ResidueField L]
    [IsScalarTower A p.asIdeal.ResidueField L] {a : A} (ha : a ∉ p.asIdeal) :
    algebraMap A L a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L,Ne,
    map_eq_zero,Ideal.algebraMap_residueField_eq_zero]
  exact ha

end BMSZ.Homogeneous
