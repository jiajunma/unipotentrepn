import CombUnipotent.Homogeneous.StableFrame

/-! # Linear combinations of descended columns -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : (ι → K) →ₗ[K] V)
  (r : V →ₗ[K] (ι → K)) (hi : LinearMap.range i = P) (hr : ∀ c, r (i c) = c)
variable {A : CoordAlg K G} [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] [DecidableEq ι] [Group G] in
theorem polynomial_combination (s : ι → G → V) (c : ι → K)
    (hs : ∀ j, PolynomialVector A (s j)) :
    PolynomialVector A (fun x ↦ ∑ j, c j • s j x) := by
  intro l
  have e : (fun x ↦ l (∑ j, c j • s j x)) = ∑ j, c j • (fun x ↦ l (s j x)) := by
    funext
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  rw [e]
  exact A.sum_mem fun j _ ↦ A.smul_mem (hs j l) _

omit [CharZero K] [IsAlgClosed K] [DecidableEq ι] in
theorem moved_sum (M : Matrix ι ι B) (c : ι → K) (x : G) (b : K) :
    b • ρ x (i ((M.map (evalAt B x)).mulVec c)) =
      ∑ j, c j • (b • movedColumn i ρ B M j x) := by
  have e (N : Matrix ι ι K) : N.mulVec c = ∑ j, c j • N.col j := by
    funext k
    rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  rw [e,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_comm]
  rfl

omit [CharZero K] [IsAlgClosed K] [Group G] in
theorem column_surjective {M : Matrix ι ι B} {x : G} (hd : M.det.val x ≠ 0) :
    Function.Surjective (M.map (evalAt B x)).mulVec := by
  rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change ((evalAt B x).mapMatrix M).det ≠ 0
  rw [← AlgHom.map_det]
  exact hd

end BMSZ.Homogeneous
