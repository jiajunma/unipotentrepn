import CombUnipotent.LeviExtension.PencilColumnEmbedding
import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The pencil columns yield the required linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)

/-- The pencil columns yield the required linear equivalence. -/
theorem pencil_column_inverse (he : Q.ε = 1) (hu : Q.B u u = 0) (hv : Q.B v v = 0) (hp : Q.B u v = 1) (hg : Q.gradingSignature = (1, 1)) : ∃ f : (ℂ × ℂ) ≃ₗ[ℂ] V, ∀ a b : ℂ, f (a, b) = a • u + b • v := by
  let T : (ℂ × ℂ) →ₗ[ℂ] V :=
    { toFun := fun x => x.1 • u + x.2 • v
      map_add' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        change (a + c) • u + (b + d) • v =
          (a • u + b • v) + (c • u + d • v)
        simp only [add_smul]
        abel
      map_smul' := by
        rintro r ⟨a, b⟩
        change (r * a) • u + (r * b) • v =
          r • (a • u + b • v)
        simp [smul_add, smul_smul] }
  have hinj : Function.Injective T := by
    have h := pencil_column_embedding (Q := Q) (u := u) (v := v)
      he hu hv hp
    intro x y hxy
    apply h
    exact hxy
  have hV : finrank ℂ V = 2 := by
    have hsum := Q.gradingSignature_sum
    rw [hg] at hsum
    simpa using hsum.symm
  have hdom : finrank ℂ (ℂ × ℂ) = 2 := by
    rw [finrank_prod]
    simp
  have hdim : finrank ℂ (ℂ × ℂ) = finrank ℂ V :=
    hdom.trans hV.symm
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, ?_⟩
  intro a b
  rfl

end BMSZ.Theory.LeviExtension.Effective
