import CombUnipotent.CountingProof.CartanPlaneRange

/-! # A simultaneous operator criterion on each prescribed plane -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {G : Type*} [Group G] {s : Kind}

/-- The equation is one-sided. We impose no condition on the kernel of P. -/
def Held (L : Subgroup (V ≃ₗ[ℂ] V)) (P : V →ₗ[ℂ] V) : Prop :=
  ∀ g ∈ L, ∀ x, P (g (P x)) = g (P x)

omit [FiniteDimensional ℂ V] in
theorem held_iff (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    {P : V →ₗ[ℂ] V} (hp : IsIdempotentElem P) :
    Held (H.map π) P ↔
      H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) (LinearMap.range P)).comap π := by
  refine Iff.trans ?_ (Iff.trans (stability_iff (H.map π) (LinearMap.range P))
    Subgroup.map_le_iff_le_comap)
  exact ⟨fun h g hg ↦ (compression_iff hp g).mp (h g hg),
    fun h g hg ↦ (compression_iff hp g).mpr (h g hg)⟩

/-- The two unitary labels have the same equations, including twice the rank. -/
def UnitaryEq (k : ℕ) (L : Subgroup (V ≃ₗ[ℂ] V)) (A : UnitaryData V)
    (P : V →ₗ[ℂ] V) : Prop :=
  Held L P ∧ (∀ x y, A.form.B (P x) (P y) = 0) ∧ 2 * finrank ℂ (LinearMap.range P) = k

/-- The bilinear test also imposes the equation for the conjugate-linear map. -/
def ClassicalEq (k : ℕ) (L : Subgroup (V ≃ₗ[ℂ] V)) (A : ClassicalData s V)
    (P : V →ₗ[ℂ] V) : Prop :=
  Held L P ∧ (∀ x, P (A.J (P x)) = A.J (P x)) ∧ (∀ x y, A.B (P x) (P y) = 0) ∧
    finrank ℂ (LinearMap.range P) = k

omit [FiniteDimensional ℂ V] in
theorem unitary_at (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    (A : UnitaryData V) (X : Submodule ℂ V) :
    (∃ P : V →ₗ[ℂ] V, IsIdempotentElem P ∧ LinearMap.range P = X ∧
      UnitaryEq k (H.map π) A P) ↔
    H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
      X ≤ A.form.perp X ∧ 2 * finrank ℂ X = k := by
  constructor
  · rintro ⟨P, hp, rfl, hg, hb, hk⟩
    exact ⟨(held_iff π H hp).mp hg, fun {x} hx ↦ (compressed_form P A.form.B).mp hb x hx, hk⟩
  obtain ⟨P, hp, rfl⟩ := projection_exists X
  rintro ⟨hg, hb, hk⟩
  exact ⟨P, hp, rfl, (held_iff π H hp).mpr hg,
    (compressed_form P A.form.B).mpr (fun _ hx ↦ hb hx), hk⟩

theorem classical_at (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    (A : ClassicalData s V) (X : Submodule ℂ V) :
    (∃ P : V →ₗ[ℂ] V, IsIdempotentElem P ∧ LinearMap.range P = X ∧
      ClassicalEq k (H.map π) A P) ↔
    H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
      Isotropic A.space X ∧ finrank ℂ X = k := by
  constructor
  · rintro ⟨P, hp, rfl, hg, hj, hb, hk⟩
    exact ⟨(held_iff π H hp).mp hg,
      ⟨(compression_iff hp A.J).mp hj, (compressed_form P (fun x y ↦ A.B x y)).mp hb⟩, hk⟩
  obtain ⟨P, hp, rfl⟩ := projection_exists X
  rintro ⟨hg, hi, hk⟩
  exact ⟨P, hp, rfl, (held_iff π H hp).mpr hg, (compression_iff hp A.J).mpr hi.real,
    (compressed_form P (fun x y ↦ A.B x y)).mpr hi.null, hk⟩

end BMSZ.Counting.Standard.CartanPlane
