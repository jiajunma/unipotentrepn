import CombUnipotent.Theory.FineSections
import CombUnipotent.Theory.FineExteriorSimple
import CombUnipotent.Classical.Models

/-! # Real Levi matrices in the fixed coordinates of the isotropic flag -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

variable {b : DualPart} {n : ℕ} (e : Fin n ≃ Slots b)

/-- Write a real matrix indexed by the ordered blocks in the chosen
complex coordinates of the maximal isotropic space. -/
def toCoord : Matrix (Slots b) (Slots b) ℝ →* Matrix (Fin n) (Fin n) ℂ where
  toFun M := .of fun i j ↦ (M (e i) (e j) : ℂ)
  map_one' := by
    ext i j
    simp [Matrix.one_apply,apply_ite Complex.ofReal]
  map_mul' M N := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_mul]
    exact (e.sum_comp fun k ↦ (M (e i) k : ℂ) * N k (e j)).symm

theorem toCoord_injective : Function.Injective (toCoord e) := by
  intro M N h
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  exact Complex.ofReal_injective (congrArg (fun T ↦ T i j) h)

/-- The Gram equation for a projected matrix is the original real
orthogonality condition. -/
theorem toCoord_orth (M : Matrix (Slots b) (Slots b) ℝ) :
    (toCoord e M)ᵀ * toCoord e M = 1 ↔ Mᵀ * M = 1 := by
  change toCoord e Mᵀ * toCoord e M = 1 ↔ _
  rw [← map_mul,← (toCoord e).map_one, (toCoord_injective e).eq_iff]

/-- The compact Levi image is detected by the positive Hermitian form
on the isotropic frame. -/
theorem orth_of_metric {q : standard b ℝ}
    (h : ∀ x y : Coord n, (toCoord e q.val.val *ᵥ x) ⬝ᵥ star (toCoord e q.val.val *ᵥ y) =
      x ⬝ᵥ star y) : FineExterior.Orth q := by
  have ht : q.val.valᵀ * q.val.val = 1 := by
    rw [← toCoord_orth e]
    ext i j
    specialize h (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
    simpa [toCoord,Matrix.mul_apply,dotProduct,Pi.single_apply,Matrix.one_apply,
      Function.swap,eq_comm] using h
  change q.val.valᵀ = q.val.inv
  calc
    _ = q.val.valᵀ * (q.val.val * q.val.inv) := by rw [q.val.val_inv,mul_one]
    _ = q.val.inv := by rw [← mul_assoc,ht,one_mul]

theorem orth_reindex {q : standard b ℝ} (hq : FineExterior.Orth q) :
    q.val.val.submatrix e e ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have h : (toCoord e q.val.val)ᵀ * toCoord e q.val.val = 1 := by
    rw [toCoord_orth,hq,q.val.inv_val]
  ext i j
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply,toCoord,Matrix.one_apply,Function.swap,
    apply_ite Complex.ofReal] using congrArg (fun M ↦ M i j) h

end BMSZ.Theory.FineMatrix
