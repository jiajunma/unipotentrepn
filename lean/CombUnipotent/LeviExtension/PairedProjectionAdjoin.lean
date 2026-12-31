import CombUnipotent.LeviExtension.RelationPairRing
import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.RelationPairValue

/-! # Every element of the adjoin has a compatible component in D -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A R Ω : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] {ι : Type}

/-- Every element of the adjoin has a compatible component in D. -/
theorem paired_projection_adjoin (D : Subalgebra ℂ (R × Ω)) (j : A →ₐ[ℂ] R) (b : ι → A)
    (hb : ∀ i : ι, ∃ z : Ω, (j (b i), z) ∈ D) (x : A)
    (hx : x ∈ Algebra.adjoin ℂ (Set.range b)) : ∃ z : Ω, (j x, z) ∈ D := by
  refine Algebra.adjoin_induction
    (motive := fun a _ => ∃ z : Ω, (j a, z) ∈ D) ?_ ?_ ?_ ?_ hx
  · rintro a ⟨i, rfl⟩
    exact hb i
  · intro c
    refine ⟨algebraMap ℂ Ω c, ?_⟩
    have hpair :
        (j (algebraMap ℂ A c), algebraMap ℂ Ω c) =
          algebraMap ℂ (R × Ω) c := by
      rw [j.commutes c]
      rfl
    rw [hpair]
    exact D.algebraMap_mem c
  · rintro u v hu hv ⟨zᵤ, hzᵤ⟩ ⟨zᵥ, hzᵥ⟩
    refine ⟨zᵤ + zᵥ, ?_⟩
    simpa using D.add_mem hzᵤ hzᵥ
  · rintro u v hu hv ⟨zᵤ, hzᵤ⟩ ⟨zᵥ, hzᵥ⟩
    refine ⟨zᵤ * zᵥ, ?_⟩
    simpa using D.mul_mem hzᵤ hzᵥ

end BMSZ.Theory.LeviExtension.Effective
