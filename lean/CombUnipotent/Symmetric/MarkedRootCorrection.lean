import CombUnipotent.Symmetric.MarkedRootSumTerms

/-! # The root correction as a functional on the diagonal Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  {n : ℕ} {B : Basis (Fin n) ℂ V} {x : Marked n} {u : Bool}
  {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G}
  (h : CircleCoordinates ρ φ K B x u) (a : S n) (C : Dual ℂ (diagonalLie B) → Prop)

def compactPairs (B : Basis (Fin n) ℂ V) (C : Dual ℂ (diagonalLie B) → Prop)
    (i j : Fin n) : Prop := C (root B i j)

include h

theorem CircleCoordinates.correction_sum :
    rootCorrection B a (complexTangent ρ φ K) C = ∑ i, ∑ j,
      ((x.rootCoeff u a (compactPairs B C) i j : ℂ) / 2) • root B i j := by
  rw [rootCorrection_terms, sum_positives]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact correctionTerm_pair B a _ C x u i j (imaginary_coroot_iff B h)

theorem CircleCoordinates.correction_axis (k : Fin n) :
    rootCorrection B a (complexTangent ρ φ K) C (basisAxis B k) =
      (x.delta2 u a (compactPairs B C) k : ℂ) / 2 := by
  rw [h.correction_sum]
  simp only [LinearMap.sum_apply]
  refine Eq.trans ?_ (delta2_div_two x u a (compactPairs B C) k)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact half_root_axis B i j k _ (root_axis_entry B i j k)

theorem CircleCoordinates.correction_eq :
    rootCorrection B a (complexTangent ρ φ K) C =
      weight B (fun i ↦ (x.delta2 u a (compactPairs B C) i : ℂ) / 2) :=
  weight_ext B fun i ↦ (h.correction_axis a C i).trans
    (weight_axis B (fun j ↦ (x.delta2 u a (compactPairs B C) j : ℂ) / 2) i).symm

theorem CircleCoordinates.rootCorrection_apply (d : diagonalLie B) :
    rootCorrection B a (complexTangent ρ φ K) C d =
      (∑ i, (x.delta2 u a (compactPairs B C) i : ℂ) * coordinate B i d) / 2 :=
  evaluate_half_weight B _ _ (h.correction_eq a C) d

/-- At every lattice translate, the actual positive roots and the transpose
inverse of the abstract Cartan map give the prescribed doubled weight. -/
theorem CircleCoordinates.shiftedWeight_eq (w ν : Fin n → ℤ) :
    xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) +
      rootCorrection B a (complexTangent ρ φ K) C =
        weight B (fun i ↦ (x.actualWeight u (compactPairs B C) w a ν i : ℂ) / 2) :=
  shifted_weight_of_axes B a x u _ w ν _ (h.correction_axis a C)

theorem CircleCoordinates.shiftedWeight_apply (w ν : Fin n → ℤ) (d : diagonalLie B) :
    (xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) +
      rootCorrection B a (complexTangent ρ φ K) C) d =
        (∑ i, (x.actualWeight u (compactPairs B C) w a ν i : ℂ) * coordinate B i d) / 2 :=
  evaluate_half_weight B _ _ (h.shiftedWeight_eq a C w ν) d

theorem CircleCoordinates.shiftedWeight_derivative (w ν : Fin n → ℤ) (v : x.motions u) :
    (xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) +
      rootCorrection B a (complexTangent ρ φ K) C) ((diagonalEquiv B).symm v.val) =
        derivative (x.actualWeight u (compactPairs B C) w a ν) v := by
  rw [h.shiftedWeight_eq a C w ν, weight_derivative]

end BMSZ.Counting.Symmetric.Marked.Cartan
