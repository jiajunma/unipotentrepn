import CombUnipotent.Homogeneous.CocycleTransfer

/-! # Spreading simultaneous identities on a fibre product -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  [Algebra A L] [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [IsScalarTower K A L] [IsAlgClosed L] [Algebra.FiniteType K B] (π : A →ₐ[K] B)

include hp

/-- If equations hold on all pairs of lifts of the generic point, the
same equations hold on every pair over a single nonempty open. -/
theorem spread_pair {ι : Type*} [Finite ι] (s t : ι → B ⊗[K] B)
    (h : ∀ x y : B →ₐ[K] L, Above π x → Above π y →
      ∀ i, pairEval x y (s i) = pairEval x y (t i)) :
    ∃ a ∉ p.asIdeal, ∀ u v : B →ₐ[K] K, u (π a) ≠ 0 → (∀ c, u (π c) = v (π c)) →
      ∀ i, pairEval u v (s i) = pairEval u v (t i) := by
  have : Algebra.FiniteType K (B ⊗[K] B) := finite_pair
  let l : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[K] B ⊗[K] B := Algebra.TensorProduct.includeRight
  let Z := Set.range (fun c ↦ l (π c) - r (π c))
  have he (φ : B ⊗[K] B →ₐ[K] L) (hφ : Above (l.comp π) φ)
      (hz : ∀ z ∈ Z, φ z = 0) (i : ι) : φ (s i - t i) = 0 := by
    have hr : Above π (φ.comp r) := by
      intro c
      have e := hz _ ⟨c,rfl⟩
      rw [map_sub,sub_eq_zero] at e
      exact e.symm.trans (hφ c)
    have e := h (φ.comp l) (φ.comp r) hφ hr i
    unfold l r at e
    rwa [map_sub,sub_eq_zero,← pair_unique φ]
  obtain ⟨a,ha,he'⟩ := spread_list (L := L) p hp (l.comp π) Z (fun i ↦ s i - t i) he
  refine ⟨a,ha,fun u v hu huv i ↦ ?_⟩
  have hn : pairEval u v (l (π a)) ≠ 0 := by
    simpa [l,pair_tmul] using hu
  have hz : ∀ z ∈ Z, pairEval u v z = 0 := by
    rintro _ ⟨c,rfl⟩
    simp [l,r,pair_tmul,huv]
  simpa only [map_sub,sub_eq_zero] using he' _ hn hz i

end BMSZ.Homogeneous
