import CombUnipotent.Fock.CovariantInvolution

/-! # Both standard tensor actions preserve the product Hermitian form -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

namespace Signature
open Matrix
open scoped ComplexConjugate

abbrev Product (a b : GroupLabel) := Matrix (Axis a) (Axis b) ℂ

def hermitian (a b : GroupLabel) (Z W : Product a b) : ℂ :=
  ∑ i, sign i * Q b (Z.row i) (W.row i)

theorem hermitian_pure (a b : GroupLabel) (x y : V a) (u v : V b) :
    hermitian a b (vecMulVec x u) (vecMulVec y v) = Q a x y * Q b u v := by
  rw [Q,Finset.sum_mul]
  simp only [hermitian,Q,row_apply,vecMulVec_apply,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem hermitian_swap (a b : GroupLabel) (Z W : Product a b) :
    hermitian b a Zᵀ Wᵀ = hermitian a b Z W := by
  simp only [hermitian,Q,row_apply,transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem right_row (a b : GroupLabel) (Z : Product a b) (A : Sq b) (i : Axis a) :
    (Z * Aᵀ).row i = A *ᵥ Z.row i := by
  funext j
  simp [Matrix.mul_apply,mulVec,dotProduct,mul_comm]

theorem hermitian_right (a b : GroupLabel) (h : group b) (Z W : Product a b) :
    hermitian a b (Z * (projection b h)ᵀ) (W * (projection b h)ᵀ) = hermitian a b Z W := by
  unfold hermitian
  exact Finset.sum_congr rfl fun i _ ↦ by rw [right_row a b,right_row a b,form_preserved h]

theorem hermitian_left (a b : GroupLabel) (g : group a) (Z W : Product a b) :
    hermitian a b (projection a g * Z) (projection a g * W) = hermitian a b Z W := by
  rw [← hermitian_swap a b,transpose_mul,transpose_mul,hermitian_right,hermitian_swap]

/-- The standard tensor action in matrix coordinates. -/
def ordinary (a b : GroupLabel) :
    Representation ℂ (group a × group b) (Product a b) where
  toFun x :=
    { toFun := fun Z ↦ projection a x.1 * Z * (projection b x.2)ᵀ
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro Z
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro Z
    simp [mul_apply_eq_comp,Matrix.transpose_mul,Matrix.mul_assoc]

/-- Conjugate only the second group element, including its phase. -/
def alternative (a b : GroupLabel) :
    Representation ℂ (group a × group b) (Product a b) :=
  MonoidHom.comp (ordinary a b) ((MonoidHom.id _).prodMap (involution b).toMonoidHom)

theorem ordinary_pure (a b : GroupLabel) (g : group a) (h : group b) (x : V a) (u : V b) :
    ordinary a b (g,h) (vecMulVec x u) =
      vecMulVec (projection a g *ᵥ x) (projection b h *ᵥ u) := by
  change projection a g * vecMulVec x u * (projection b h)ᵀ = _
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem alternative_pure (a b : GroupLabel) (g : group a) (h : group b) (x : V a) (u : V b) :
    alternative a b (g,h) (vecMulVec x u) =
      vecMulVec (projection a g *ᵥ x) (conj ∘ (projection b h *ᵥ (conj ∘ u))) := by
  rw [← involution_mulVec]
  exact ordinary_pure a b g (involution b h) x u

theorem ordinary_preserves (a b : GroupLabel) (g : group a) (h : group b) (Z W : Product a b) :
    hermitian a b (ordinary a b (g,h) Z) (ordinary a b (g,h) W) = hermitian a b Z W :=
  (hermitian_right a b h (projection a g * Z) (projection a g * W)).trans (hermitian_left a b g Z W)

theorem alternative_preserves (a b : GroupLabel) (g : group a) (h : group b) (Z W : Product a b) :
    hermitian a b (alternative a b (g,h) Z) (alternative a b (g,h) W) = hermitian a b Z W :=
  ordinary_preserves a b g (involution b h) Z W

end Signature

end BMSZ.UnitaryFock.Covariant
