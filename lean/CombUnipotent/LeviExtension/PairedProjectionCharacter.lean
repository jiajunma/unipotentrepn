import CombUnipotent.LeviExtension.PairedProjectionUnique
import CombUnipotent.LeviExtension.RelationPairRing

/-! # Choose values from the relation and prove they define an algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A R Ω : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] {ι : Type}

/-- Choose values from the relation and prove they define an algebra homomorphism. -/
theorem paired_projection_character (D : Subalgebra ℂ (R × Ω)) (h0 : ∀ z : Ω, ((0 : R), z) ∈ D → z = 0) (j : A →ₐ[ℂ] R) (hj : ∀ a : A, ∃ z : Ω, (j a, z) ∈ D) : ∃ e : A →ₐ[ℂ] Ω, ∀ (a : A) (z : Ω), (j a, z) ∈ D ↔ e a = z := by
  classical
  have huniq : ∀ {x : R} {z w : Ω}, (x, z) ∈ D → (x, w) ∈ D → z = w := by
    intro x z w hz hw
    have hsub := D.sub_mem hz hw
    have hzero : ((0 : R), z - w) ∈ D := by
      simpa using hsub
    exact sub_eq_zero.mp (h0 (z - w) hzero)
  let e₀ : A → Ω := fun a => Classical.choose (hj a)
  have he (a : A) : (j a, e₀ a) ∈ D :=
    Classical.choose_spec (hj a)
  let e : A →ₐ[ℂ] Ω :=
    { toFun := e₀
      map_zero' := by
        apply h0
        simpa using he 0
      map_one' := by
        have h1 : (j 1, e₀ 1) ∈ D := he 1
        rw [map_one] at h1
        have hD : ((1 : R), (1 : Ω)) ∈ D := by
          change (1 : R × Ω) ∈ D
          exact D.one_mem
        exact huniq h1 hD
      map_add' := by
        intro a b
        have hadd : (j a + j b, e₀ a + e₀ b) ∈ D := by
          simpa using D.add_mem (he a) (he b)
        have hadd' : (j (a + b), e₀ a + e₀ b) ∈ D := by
          rw [map_add j]
          exact hadd
        exact huniq (he (a + b)) hadd'
      map_mul' := by
        intro a b
        have hmul : (j a * j b, e₀ a * e₀ b) ∈ D := by
          simpa using D.mul_mem (he a) (he b)
        have hmul' : (j (a * b), e₀ a * e₀ b) ∈ D := by
          rw [map_mul j]
          exact hmul
        exact huniq (he (a * b)) hmul'
      commutes' := by
        intro c
        have hD : (algebraMap ℂ R c, algebraMap ℂ Ω c) ∈ D := by
          simpa using D.algebraMap_mem c
        have hD' : (j (algebraMap ℂ A c), algebraMap ℂ Ω c) ∈ D := by
          rw [j.commutes c]
          exact hD
        exact huniq (he (algebraMap ℂ A c)) hD' }
  refine ⟨e, ?_⟩
  intro a z
  constructor
  · intro h
    change e₀ a = z
    exact huniq (he a) h
  · intro h
    change e₀ a = z at h
    rw [← h]
    exact he a

end BMSZ.Theory.LeviExtension.Effective
