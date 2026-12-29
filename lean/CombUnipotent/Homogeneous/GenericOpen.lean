import CombUnipotent.Homogeneous.Specialization

/-! # One open subset valid for every closed fibre -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]

variable [Algebra K A] [Algebra K B] (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  [Algebra A L] [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [Algebra K L] [IsScalarTower K A L] [IsAlgClosed L]
  (π : A →ₐ[K] B)

/-- Maps to a common field with the prescribed base point. -/
def Above (φ : B →ₐ[K] L) := ∀ a, φ (π a) = algebraMap A L a

include hp
variable [Algebra.FiniteType K B]

theorem generic_point (h : ∀ a, π a = 0 → a ∈ p.asIdeal) :
    ∃ φ : B →ₐ[K] L, Above π φ := by
  let _ := π.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType K A B
  obtain ⟨φ⟩ := generic_lift (B := B) (L := L) p hp (fun {a} ha ↦ h a ha)
  exact ⟨φ.restrictScalars K,fun a ↦ φ.commutes a⟩

theorem avoid (h : ∀ φ : B →ₐ[K] L, Above π φ → False) :
    ∃ a ∉ p.asIdeal, π a = 0 := by
  by_contra! he
  obtain ⟨φ,hφ⟩ := generic_point (L := L) p hp π (fun a ha ↦ by
    by_contra hn
    exact he a hn ha)
  exact h φ hφ

/-- For a polynomial nonvanishing on all generic lifts, invert a single
function from the base to obtain nonvanishing on every remaining fibre. -/
theorem spread_ne {t : B} (h : ∀ φ : B →ₐ[K] L, Above π φ → φ t ≠ 0) :
    ∃ a ∉ p.asIdeal, ∀ ψ : B →ₐ[K] K, ψ (π a) ≠ 0 → ψ t ≠ 0 := by
  let I := Ideal.span ({t} : Set B)
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨a,ha,he⟩ := avoid (L := L) p hp (q.comp π) (fun φ hφ ↦
    h (φ.comp q) hφ (by
      change φ (Ideal.Quotient.mk I t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t)),map_zero]))
  refine ⟨a,ha,fun ψ hψ hz ↦ hψ ?_⟩
  have hi : I ≤ RingHom.ker ψ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro b (rfl : b = t)
    exact hz
  exact hi (Ideal.Quotient.eq_zero_iff_mem.mp he)

/-- The vanishing counterpart. The denominator can be chosen independently
of a point of the closed fibre. -/
theorem spread_zero {t : B} (h : ∀ φ : B →ₐ[K] L, Above π φ → φ t = 0) :
    ∃ a ∉ p.asIdeal, ∀ ψ : B →ₐ[K] K, ψ (π a) ≠ 0 → ψ t = 0 := by
  let T := Localization.Away t
  let j := IsScalarTower.toAlgHom K B T
  have : Algebra.FiniteType K T := Algebra.FiniteType.trans (S := B) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers t) T)
  obtain ⟨a,ha,he⟩ := avoid (L := L) p hp (j.comp π) (fun φ hφ ↦
    ((IsLocalization.Away.algebraMap_isUnit t).map φ).ne_zero (h (φ.comp j) hφ))
  refine ⟨a,ha,fun ψ hψ ↦ ?_⟩
  by_contra ht
  let z : T →+* K := IsLocalization.Away.lift t (g := ψ.toRingHom) (isUnit_iff_ne_zero.mpr ht)
  apply hψ
  exact (IsLocalization.Away.lift_eq (S := T) t (g := ψ.toRingHom) (isUnit_iff_ne_zero.mpr ht)
    (π a)).symm.trans ((congrArg z he).trans (map_zero z))

end BMSZ.Homogeneous
