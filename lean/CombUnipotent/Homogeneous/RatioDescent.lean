import CombUnipotent.Homogeneous.ClearRatios

/-! # Descent of finitely many invariant fractions -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (π : A →ₐ[K] B) (a : A) (d : B)
  [IsAlgClosed K] [Algebra.FiniteType K B]
variable (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  {ι : Type*} [Finite ι] (f : ι → B) [CharZero K]

include hp

/-- A common denominator on the base, nonzero at the generic point,
works for the whole family. Multiplication by the open condition extends
the cleared equalities across the complement. -/
theorem descend_ratios (hi : Function.Injective π) (ha : a ∉ p.asIdeal)
    (hd : GoodDenominator π a d) (hf : ∀ i, ConstantRatio π a d (f i)) :
    ∃ b ∉ p.asIdeal, ∃ u : ι → A,
      (∀ y : B →ₐ[K] K, y (π b) ≠ 0 → y (π a) ≠ 0) ∧
      (∀ y : B →ₐ[K] K, ∀ i, y (π b) * y (f i) = y (π (u i)) * y d) ∧
      ∃ y : B →ₐ[K] K, y (π b) ≠ 0 := by
  have : CharZero p.asIdeal.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap K p.asIdeal.ResidueField).injective
  let F := AlgebraicClosure p.asIdeal.ResidueField
  obtain ⟨b,hb,e,he,v,hv⟩ := spread_ratios (L := F) π a d p f ha hd hf hp hi
  have hn := p.isPrime.mul_notMem (p.isPrime.mul_notMem ha he) hb
  refine ⟨a * e * b,hn,fun i ↦ a * e * v i,?_,?_,point_on_image (L := F) p hp π hi hn⟩
  · intro y hy
    simp only [map_mul,mul_ne_zero_iff] at hy
    exact hy.1.1
  intro y i
  rw [map_mul π _ b,map_mul π _ (v i),map_mul y _ (π b),map_mul y _ (π (v i)),
    mul_assoc,mul_assoc (y (π (a * e)))]
  by_cases h : y (π e) = 0
  · simp [map_mul,h]
  rw [hv y h i]

theorem open_ratios (hi : Function.Injective π) (ha : a ∉ p.asIdeal)
    (hd : GoodDenominator π a d) (hf : ∀ i, ConstantRatio π a d (f i)) :
    ∃ b ∉ p.asIdeal, ∃ u : ι → A, (∃ y : B →ₐ[K] K, y (π b) ≠ 0) ∧
      ∀ y : B →ₐ[K] K, y (π b) ≠ 0 → y (π a) ≠ 0 ∧ y d ≠ 0 ∧
        ∀ i, y (f i) / y d = y (π (u i)) / y (π b) := by
  obtain ⟨b,hb,u,ho,hu,hn⟩ := descend_ratios π a d p hp f hi ha hd hf
  refine ⟨b,hb,u,hn,fun y hy ↦ ⟨ho y hy,hd y (ho y hy),fun i ↦ ?_⟩⟩
  rw [div_eq_div_iff (hd y (ho y hy)) hy,mul_comm (y (f i))]
  exact hu y i

end BMSZ.Homogeneous
