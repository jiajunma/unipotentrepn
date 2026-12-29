import CombUnipotent.Theory.JAMSQuaternionDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Unique real and imaginary parts in the two general linear models -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_columns_pair (n : ℕ) :
    Function.Bijective (fun p : (Matrix (Fin n) (Fin n) ℝ) × (Matrix (Fin n) (Fin n) ℝ) ↦
      realColumns p.1 + Complex.I • realColumns p.2) := by
  let F : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ] Mat n :=
    { toFun := fun p => realColumns p.1 + Complex.I • realColumns p.2
      map_add' := by
        intro p q
        change realColumns (p.1 + q.1) + Complex.I • realColumns (p.2 + q.2) =
          (realColumns p.1 + Complex.I • realColumns p.2) +
            (realColumns q.1 + Complex.I • realColumns q.2)
        rw [real_columns_add, real_columns_add, smul_add]
        abel
      map_smul' := by
        intro t p
        change realColumns (t • p.1) + Complex.I • realColumns (t • p.2) =
          t • (realColumns p.1 + Complex.I • realColumns p.2)
        rw [real_columns_smul, real_columns_smul, smul_add]
        rw [smul_comm Complex.I t] }
  have hdim :
      Module.finrank ℝ
          (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) =
        Module.finrank ℝ (Mat n) := by
    change Module.finrank ℝ
          (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) =
      Module.finrank ℝ (Matrix (Fin n) (Fin n) ℂ)
    simp [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
      Complex.finrank_real_complex] <;> ring
  have hsurj : Function.Surjective F := by
    intro Z
    obtain ⟨x, y, hxy⟩ := real_columns_decompose Z
    refine ⟨(x, y), ?_⟩
    change realColumns x + Complex.I • realColumns y = Z
    exact hxy
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  change Function.Bijective F
  exact ⟨hinj, hsurj⟩

theorem quaternion_columns_pair (n : ℕ) :
    Function.Bijective (fun p : (Matrix (Fin n) (Fin n) (Quaternion ℝ)) × (Matrix (Fin n) (Fin
      n) (Quaternion ℝ)) ↦ quaternionColumns p.1 + Complex.I • quaternionColumns p.2) := by
  let F : (Matrix (Fin n) (Fin n) (Quaternion ℝ) × Matrix (Fin n) (Fin n) (Quaternion ℝ)) →ₗ[ℝ] Mat (n + n) :=
    { toFun := fun p => quaternionColumns p.1 + Complex.I • quaternionColumns p.2
      map_add' := by
        intro p q
        change quaternionColumns (p.1 + q.1) + Complex.I • quaternionColumns (p.2 + q.2) =
          (quaternionColumns p.1 + Complex.I • quaternionColumns p.2) +
            (quaternionColumns q.1 + Complex.I • quaternionColumns q.2)
        simp only [quaternion_columns_add, smul_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro t p
        change quaternionColumns (t • p.1) + Complex.I • quaternionColumns (t • p.2) =
          t • (quaternionColumns p.1 + Complex.I • quaternionColumns p.2)
        simp only [quaternion_columns_smul, smul_add]
        rw [smul_comm Complex.I t] }
  have hsurj : Function.Surjective F := by
    intro Z
    obtain ⟨x, y, hxy⟩ := quaternion_columns_decompose Z
    refine ⟨(x, y), ?_⟩
    simpa [F] using hxy
  have hdim : Module.finrank ℝ
      (Matrix (Fin n) (Fin n) (Quaternion ℝ) × Matrix (Fin n) (Fin n) (Quaternion ℝ)) =
      Module.finrank ℝ (Mat (n + n)) := by
    simp only [Mat, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
      Quaternion.finrank_eq_four, Complex.finrank_real_complex, Module.finrank_self]
    ring
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

end BMSZ.Theory.Paper.JAMS.Family
