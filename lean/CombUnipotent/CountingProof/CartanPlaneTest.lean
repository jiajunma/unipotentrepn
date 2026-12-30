import CombUnipotent.CountingProof.CartanPlaneProjector

/-! # Counting 6.10 on an arbitrary subgroup, with its actual action -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {G : Type*} [Group G] {s : Kind}

/-- The operator test uses the image of the subgroup on the original space. -/
def Test (k : ℕ) (L : Subgroup (V ≃ₗ[ℂ] V)) : (f : Family) → Space V f → Prop
  | .AR | .AH => fun _ ↦ True
  | .A | .cover => fun A ↦ ∃ P, IsIdempotentElem P ∧ UnitaryEq k L A P
  | .classical _ => fun A ↦ ∃ P, IsIdempotentElem P ∧ ClassicalEq k L A P

/-- The three geometric clauses in Definition 6.10, expressed by the stabilizer
of the required subspace in the given representation. -/
def Relevant (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G) :
    (f : Family) → Space V f → Prop
  | .AR | .AH => fun _ ↦ True
  | .A | .cover => fun A ↦ ∃ X : Submodule ℂ V,
      H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
        X ≤ A.form.perp X ∧ 2 * finrank ℂ X = k
  | .classical _ => fun A ↦ ∃ X : Submodule ℂ V,
      H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
        Isotropic A.space X ∧ finrank ℂ X = k

omit [FiniteDimensional ℂ V] in
theorem unitary_iff (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    (A : UnitaryData V) :
    (∃ P, IsIdempotentElem P ∧ UnitaryEq k (H.map π) A P) ↔
    ∃ X : Submodule ℂ V, H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
      X ≤ A.form.perp X ∧ 2 * finrank ℂ X = k := by
  constructor
  · rintro ⟨P, hp, h⟩
    exact ⟨LinearMap.range P, (unitary_at k π H A _).mp ⟨P, hp, rfl, h⟩⟩
  rintro ⟨X, h⟩
  obtain ⟨P, hp, _, he⟩ := (unitary_at k π H A X).mpr h
  exact ⟨P, hp, he⟩

theorem classical_iff (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    (A : ClassicalData s V) :
    (∃ P, IsIdempotentElem P ∧ ClassicalEq k (H.map π) A P) ↔
    ∃ X : Submodule ℂ V, H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap π ∧
      Isotropic A.space X ∧ finrank ℂ X = k := by
  constructor
  · rintro ⟨P, hp, h⟩
    exact ⟨LinearMap.range P, (classical_at k π H A _).mp ⟨P, hp, rfl, h⟩⟩
  rintro ⟨X, h⟩
  obtain ⟨P, hp, _, he⟩ := (classical_at k π H A X).mpr h
  exact ⟨P, hp, he⟩

theorem test_iff (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G)
    (f : Family) (A : Space V f) :
    Test k (H.map π) f A ↔ Relevant k π H f A := by
  cases f with
  | AR | AH => rfl
  | A | cover => exact unitary_iff k π H A
  | classical _ => exact classical_iff k π H A

theorem pullback {D : Type*} [Group D] (q : D →* G) (hq : Function.Surjective q)
    (k : ℕ) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G) (f : Family) (A : Space V f) :
    Relevant k (π.comp q) (H.comap q) f A ↔ Relevant k π H f A := by
  rw [← test_iff, ← test_iff, image_pullback q hq]

theorem zero (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G) (f : Family) (A : Space V f) :
    Test 0 (H.map π) f A := by
  have hz : H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) (⊥ : Submodule ℂ V)).comap π := by
    apply Subgroup.map_le_iff_le_comap.mp
    apply (stability_iff _ _).mp
    intro g _ x hx
    have he : x = 0 := hx
    rw [he, map_zero]
    exact Submodule.zero_mem _
  apply (test_iff 0 π H f A).mpr
  cases f with
  | AR | AH => trivial
  | A | cover => exact ⟨⊥, hz, bot_le, by simp⟩
  | classical _ => exact ⟨⊥, hz, Isotropic.bot _, by simp⟩

end BMSZ.Counting.Standard.CartanPlane
