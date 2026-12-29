import CombUnipotent.Homogeneous.UniformFrame

/-! # A polynomial frame on a nonempty principal open in characteristic zero -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [IsAlgClosed K] [CharZero K]
  [Algebra.FiniteType K B] (π : A →ₐ[K] B) (T : Matrix ι ι (B ⊗[K] B))

/-- Every nonzero base admits a choice of component. -/
theorem has_component (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ p : PrimeSpectrum A, p.asIdeal ∈ minimalPrimes A := by
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal A)) bot_ne_top
  exact ⟨⟨p,hp.1.1⟩,hp⟩

/-- Starting only with the pointwise cocycle equations over the base field,
construct one polynomial matrix on all lifts. Its columns are compatible
everywhere and independent on the entire preimage of a nonempty open. -/
theorem open_frame (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
    (hi : Function.Injective π) (ht : PointCocycle π T K) :
    ∃ a ∉ p.asIdeal, ∃ M : Matrix ι ι B,
      (∀ x y : B →ₐ[K] K, (∀ c, x (π c) = y (π c)) →
        evaluated T x y * M.map y = M.map x) ∧
      (∀ x : B →ₐ[K] K, x (π a) ≠ 0 → x M.det ≠ 0) ∧
      ∃ x : B →ₐ[K] K, x (π a) ≠ 0 := by
  have : CharZero p.asIdeal.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap K p.asIdeal.ResidueField).injective
  exact uniform_frame (L := AlgebraicClosure p.asIdeal.ResidueField) p hp π T hi ht

end BMSZ.Homogeneous
