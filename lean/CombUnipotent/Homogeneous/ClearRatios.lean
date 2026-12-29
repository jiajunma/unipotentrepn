import CombUnipotent.Homogeneous.GenericRatios

/-! # Common numerators and denominator for a finite system of ratios -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (π : A →ₐ[K] B) (a : A) (d : B)
  [IsAlgClosed K] [Algebra.FiniteType K B]
variable (p : PrimeSpectrum A) [Algebra A L] [Algebra p.asIdeal.ResidueField L]
  [IsScalarTower A p.asIdeal.ResidueField L] [IsGalois p.asIdeal.ResidueField L]
variable {ι : Type*} [Finite ι] (f : ι → B) (ha : a ∉ p.asIdeal) (hd : GoodDenominator π a d)
  (hf : ∀ i, ConstantRatio π a d (f i))

include ha hd hf in
theorem clear_ratios (x : B →ₐ[K] L) (hx : Above π x) :
    ∃ b ∉ p.asIdeal, ∃ u : ι → A, ∀ y : B →ₐ[K] L, Above π y →
      ∀ i, y (π b) * y (f i) = y (π (u i)) * y d := by
  choose c hc using (fun i ↦ generic_ratio π a d p ha hd (hf i) x hx)
  obtain ⟨b,hb,u,hu⟩ := clear_coordinates p c
  refine ⟨b,hb,u,fun y hy i ↦ ?_⟩
  have hn := denominator_transfer π a d hd y
    (show y (π a) ≠ 0 by rw [hy]; exact generic_ne p ha)
  rw [hy b,hy (u i),IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L (u i),
    hu i,map_mul,hc i y hy,mul_assoc,div_mul_cancel₀ _ hn,
    IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L b]

variable (hp : p.asIdeal ∈ minimalPrimes A) [IsScalarTower K A L] [IsAlgClosed L]
include ha hd hf hp L in
/-- One principal open suffices for every cleared identity. -/
theorem spread_ratios (hi : Function.Injective π) :
    ∃ b ∉ p.asIdeal, ∃ e ∉ p.asIdeal, ∃ u : ι → A,
      ∀ y : B →ₐ[K] K, y (π e) ≠ 0 → ∀ i, y (π b) * y (f i) = y (π (u i)) * y d := by
  obtain ⟨x,hx⟩ := generic_point (L := L) p hp π
    (fun _ h ↦ (hi (h.trans (map_zero π).symm)).symm ▸ p.asIdeal.zero_mem)
  obtain ⟨b,hb,u,hu⟩ := clear_ratios π a d p f ha hd hf x hx
  obtain ⟨e,he,hw⟩ := spread_list (L := L) p hp π ∅ (fun i ↦ π b * f i - π (u i) * d)
    (fun y hy _ i ↦ by rw [map_sub,map_mul,map_mul,hu y hy i,sub_self])
  exact ⟨b,hb,e,he,u,fun y hy i ↦ by
    simpa only [map_sub,map_mul,sub_eq_zero] using hw y hy (by simp) i⟩

end BMSZ.Homogeneous
