import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.FiniteStability

/-! # Points above a minimal component of the base -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]

/-- A nonzero finite type algebra has a point in any algebraically closed
extension of its ground field. -/
theorem closed_point [Algebra K B] [Algebra.FiniteType K B] [Nontrivial B]
    [Algebra K L] [IsAlgClosed L] : Nonempty (B →ₐ[K] L) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let φ : (B ⧸ m) →ₐ[K] L := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩

variable [Algebra A B]

theorem generic_nontrivial (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
    (h : RingHom.ker (algebraMap A B) ≤ p.asIdeal) :
    Nontrivial (p.asIdeal.ResidueField ⊗[A] B) := by
  apply (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mpr
  rw [RingHom.ker_eq_comap_bot] at h
  obtain ⟨q,_,hq,he⟩ := Ideal.exists_ideal_comap_le_prime p.asIdeal _ h
  rw [minimalPrimes_eq_minimals] at hp
  exact ⟨⟨q,hq⟩,PrimeSpectrum.ext (le_antisymm he (hp.2 (Ideal.comap_isPrime _ _) he))⟩

/-- The map A → κ(p) → L lifts along the given algebra. In particular
L may be the algebraic closure of the fraction field of A/p. -/
theorem generic_lift (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
    [Algebra.FiniteType A B] [Algebra p.asIdeal.ResidueField L] [Algebra A L]
    [IsScalarTower A p.asIdeal.ResidueField L] [IsAlgClosed L]
    (h : RingHom.ker (algebraMap A B) ≤ p.asIdeal) : Nonempty (B →ₐ[A] L) := by
  have := generic_nontrivial p hp h
  obtain ⟨φ⟩ := closed_point (K := p.asIdeal.ResidueField)
    (B := p.asIdeal.ResidueField ⊗[A] B) (L := L)
  exact ⟨(φ.restrictScalars A).comp Algebra.TensorProduct.includeRight⟩

end BMSZ.Homogeneous
