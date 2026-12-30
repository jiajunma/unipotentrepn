import CombUnipotent.AC.HomWeights

/-!
# Evaluation on a highest coefficient

A functional on the matrix enveloping algebra which satisfies the
right Borel relations reads central words by their shifted character.
No cyclicity or irreducibility of an ambient representation is used.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Theory.Paper.JAMS.Family Theory.CentralTrace Module
open BMSZ.Counting.Continuation.AV

variable {n : ℕ}

theorem read_upper (l : Fin n → ℂ) (F : Dual ℂ (Family.linear.U n))
    (hu : ∀ u, ∀ i j : Fin n, i < j → F (u * generator i j) = 0)
    (hd : ∀ u i, F (u * generator i i) = (l i - halfRoot n i) * F u)
    (u : Family.linear.U n) (x : matrixUpper .linear n) :
    F (u * ι ℂ x.val) =
      (spectralWeight l - matrixRho .linear n) (upperProjection .linear n x) * F u := by
  rw [diagonal_weight,Finset.sum_mul]
  have he : ι ℂ x.val = ∑ i, ∑ j, x.val.val i j • generator i j := by
    have t := congrArg (ι ℂ : Family.linear.Lie n →ₗ⁅ℂ⁆ Family.linear.U n)
      (lie_expansion x.val)
    simpa only [map_sum,map_smul,generator] using t.symm
  rw [he]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,upperProjection_diag]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji ↦ ?_),hd]
  · ring
  rcases lt_or_gt_of_ne hji with h|h
  · rw [(upper_iff_entries _).mp x.prop i j h,zero_mul]
  rw [hu _ _ _ h,mul_zero]

theorem read_center (l : Fin n → ℂ) (F : Dual ℂ (Family.linear.U n))
    (hu : ∀ u, ∀ i j : Fin n, i < j → F (u * generator i j) = 0)
    (hd : ∀ u i, F (u * generator i i) = (l i - halfRoot n i) * F u)
    (z : Center n) : F z.val = charAt l z * F 1 := by
  have hk (v : Family.linear.U n)
      (hv : v ∈ (matrixRoots .linear n).relations (spectralWeight l)) :
      ∀ u, F (u * v) = 0 := by
    change v ∈ Submodule.span (Family.linear.U n) (Set.range (upperRelation
      (spectralWeight l - matrixRho .linear n))) at hv
    induction hv using Submodule.span_induction with
    | mem _ hr =>
      obtain ⟨x,rfl⟩ := hr
      intro u
      change F (u * (ι ℂ x.val - algebraMap ℂ _ ((spectralWeight l -
        matrixRho .linear n) (upperProjection .linear n x)))) = 0
      rw [mul_sub,map_sub,read_upper l F hu hd,Algebra.algebraMap_eq_smul_one,
        mul_smul_comm,mul_one,map_smul,smul_eq_mul,sub_self]
    | zero => intro u; rw [mul_zero,map_zero]
    | add x y _ _ hx hy => intro u; rw [mul_add,map_add,hx,hy,zero_add]
    | smul c v _ hv => intro u; exact mul_assoc u c v ▸ hv (u*c)
  have ht : F (1 * (z.val - algebraMap ℂ _ (charAt l z))) = 0 :=
    hk _ ((matrixRoots .linear n).canonical.on_verma (spectralWeight l) z) 1
  rw [one_mul,map_sub,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,sub_eq_zero] at ht
  exact ht

end BMSZ.AC.TypeA
