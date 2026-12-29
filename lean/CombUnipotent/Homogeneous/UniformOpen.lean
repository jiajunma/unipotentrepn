import CombUnipotent.Homogeneous.GenericOpen

/-! # Simultaneous equations on one open subset of the base -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]

theorem open_point [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]
    (p : PrimeSpectrum A) {a : A} (ha : a ∉ p.asIdeal) :
    ∃ ψ : A →ₐ[K] K, ψ a ≠ 0 :=
  specialize_ne (IsScalarTower.toAlgHom K A p.asIdeal.ResidueField)
    (fun h ↦ ha (Ideal.algebraMap_residueField_eq_zero.mp h))

theorem single_open {ι : Type*} [Finite ι] (p : PrimeSpectrum A)
    [Algebra K A] (P : ι → (A →ₐ[K] K) → Prop)
    (h : ∀ i, ∃ a ∉ p.asIdeal, ∀ x : A →ₐ[K] K, x a ≠ 0 → P i x) :
    ∃ a ∉ p.asIdeal, ∀ x : A →ₐ[K] K, x a ≠ 0 → ∀ i, P i x := by
  let _ := Fintype.ofFinite ι
  choose a ha he using h
  refine ⟨∏ i, a i,fun hf ↦ ?_,fun x hx i ↦ he i x ?_⟩
  · obtain ⟨i,_,hi⟩ := p.isPrime.prod_mem_iff.mp hf
    exact ha i hi
  · rw [map_prod,Finset.prod_ne_zero_iff] at hx
    exact hx _ (Finset.mem_univ i)

variable [Algebra K A] [Algebra K B] (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  [Algebra A L] [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [Algebra K L] [IsScalarTower K A L] [IsAlgClosed L]
  (π : A →ₐ[K] B)

include hp
variable [Algebra.FiniteType K B]

/-- Keep every equation cutting out the common fibre, even if the list of
equations is infinite. -/
theorem spread_equations (Z : Set B) (t : B)
    (h : ∀ φ : B →ₐ[K] L, Above π φ → (∀ z ∈ Z, φ z = 0) → φ t = 0) :
    ∃ a ∉ p.asIdeal, ∀ ψ : B →ₐ[K] K, ψ (π a) ≠ 0 → (∀ z ∈ Z, ψ z = 0) → ψ t = 0 := by
  let I := Ideal.span Z
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨a,ha,he⟩ := spread_zero (L := L) p hp (q.comp π) (t := q t)
    (fun φ hφ ↦ h (φ.comp q) hφ (by
      intro z hz
      change φ (Ideal.Quotient.mk I z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz),map_zero]))
  refine ⟨a,ha,fun ψ hψ hz ↦ ?_⟩
  have hi : I ≤ RingHom.ker ψ.toRingHom := Ideal.span_le.mpr (fun _ h ↦ hz _ h)
  exact he (Ideal.Quotient.liftₐ I ψ fun _ h ↦ hi h) hψ

/-- A finite system of identities on the generic fibre holds above one common open set. -/
theorem spread_list {ι : Type*} [Finite ι] (Z : Set B) (t : ι → B)
    (h : ∀ φ : B →ₐ[K] L, Above π φ → (∀ z ∈ Z, φ z = 0) → ∀ i, φ (t i) = 0) :
    ∃ a ∉ p.asIdeal, ∀ ψ : B →ₐ[K] K, ψ (π a) ≠ 0 →
      (∀ z ∈ Z, ψ z = 0) → ∀ i, ψ (t i) = 0 := by
  let P (i : ι) (x : A →ₐ[K] K) := ∀ ψ : B →ₐ[K] K, ψ.comp π = x →
    (∀ z ∈ Z, ψ z = 0) → ψ (t i) = 0
  have he (i) : ∃ a ∉ p.asIdeal, ∀ x : A →ₐ[K] K, x a ≠ 0 → P i x := by
    obtain ⟨a,ha,hh⟩ := spread_equations (L := L) p hp π Z (t i)
      (fun φ hf hz ↦ h φ hf hz i)
    exact ⟨a,ha,by rintro _ hx ψ rfl; exact hh ψ hx⟩
  obtain ⟨a,ha,hh⟩ := single_open p P he
  exact ⟨a,ha,fun ψ hψ hz i ↦ hh (ψ.comp π) hψ i ψ rfl hz⟩

end BMSZ.Homogeneous
