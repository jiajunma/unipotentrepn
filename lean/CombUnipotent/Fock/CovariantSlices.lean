import CombUnipotent.Fock.CovariantIdentification
import CombUnipotent.Fock.CovariantAmbient

/-! # The two consecutive tensor restrictions in the three-box test -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

namespace Signature
open Matrix
open scoped ComplexConjugate

/-- A reindexing by positive and negative copies. -/
structure Indexing (a : GroupLabel) (I J : Type) where
  axes : (I ⊕ J) ≃ Axis a
  signed : ∀ s, sign (axes s) = sign s

namespace Indexing
variable {a : GroupLabel} {I J : Type} (D : Indexing a I J)

def read : Product a middle ≃ₗ[ℂ] ((I ⊕ J) → Plane) where
  toFun Z s := plane (Z.row (D.axes s))
  invFun f := Matrix.of fun i ↦ plane.symm (f (D.axes.symm i))
  left_inv := by
    intro Z
    ext i k
    simp
  right_inv := by
    intro f
    funext s
    change plane (plane.symm (f (D.axes.symm (D.axes s)))) = _
    rw [Equiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  map_add' Z W := by funext s; exact plane.map_add _ _
  map_smul' c Z := by funext s; exact plane.map_smul c _

theorem read_action (h : group middle) (Z : Product a middle) (s : I ⊕ J) :
    D.read (ordinary a middle (1,h) Z) s = act (matrix (identify h)) (D.read Z s) := by
  change plane ((projection a 1 * Z * (projection middle h)ᵀ).row (D.axes s)) = _
  rw [map_one,Matrix.one_mul,right_row a middle,plane_action]
  rfl

variable [Fintype I] [Fintype J]

theorem read_form (Z W : Product a middle) :
    hermitian a middle Z W = ∑ s, sign s * form (D.read Z s) (D.read W s) := by
  symm
  refine Fintype.sum_equiv D.axes _ _ fun s ↦ ?_
  change sign s * form (plane _) (plane _) = _
  rw [form_plane,D.signed]

theorem read_omega (Z W : Product a middle) :
    omega (embed (D.read Z)) (embed (D.read W)) =
      hermitian a middle Z W - conj (hermitian a middle Z W) := by
  rw [omega_embed,D.read_form,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul]
  cases s <;> simp [sign]
  abel

end Indexing

def upperIndex : Indexing upper (Fin 2) Unit := by
  change Indexing (false,(2,1)) (Fin 2) Unit
  refine ⟨Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.ofUnique Unit (Fin 1)),?_⟩
  intro s
  cases s <;> rfl

def lowerIndex : Indexing circle Unit Empty := by
  change Indexing (false,(1,0)) Unit Empty
  refine ⟨Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.equivOfIsEmpty Empty (Fin 0)),?_⟩
  intro s
  cases s <;> rfl

/-- Swapping the two tensor factors is a genuine complex linear map,
and does not conjugate the middle action. -/
def lowerRead : Product middle circle ≃ₗ[ℂ] ((Unit ⊕ Empty) → Plane) where
  toFun Z := lowerIndex.read Zᵀ
  invFun f := (lowerIndex.read.symm f)ᵀ
  left_inv Z := by simp
  right_inv f := by simp
  map_add' Z W := by rw [transpose_add,map_add]
  map_smul' c Z := by rw [transpose_smul,map_smul,RingHom.id_apply]

theorem upper_action (h : group middle) (Z : Product upper middle) (s : Fin 2 ⊕ Unit) :
    upperIndex.read (ordinary upper middle (1,h) Z) s =
      act (matrix (identify h)) (upperIndex.read Z s) :=
  upperIndex.read_action h Z s

theorem lower_action (h : group middle) (Z : Product middle circle) (s : Unit ⊕ Empty) :
    lowerRead (ordinary middle circle (h,1) Z) s = act (matrix (identify h)) (lowerRead Z s) := by
  have eq : (ordinary middle circle (h,1) Z)ᵀ = ordinary circle middle (1,h) Zᵀ := by
    change (projection middle h * Z * (projection circle 1)ᵀ)ᵀ =
      projection circle 1 * Zᵀ * (projection middle h)ᵀ
    rw [transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc]
  change lowerIndex.read (ordinary middle circle (h,1) Z)ᵀ s = _
  rw [eq,Indexing.read_action]
  rfl

theorem upper_omega (Z W : Product upper middle) :
    omega (embed (upperIndex.read Z)) (embed (upperIndex.read W)) =
      hermitian upper middle Z W - conj (hermitian upper middle Z W) :=
  upperIndex.read_omega Z W

theorem lower_omega (Z W : Product middle circle) :
    omega (embed (lowerRead Z)) (embed (lowerRead W)) =
      hermitian middle circle Z W - conj (hermitian middle circle Z W) := by
  rw [← hermitian_swap]
  exact lowerIndex.read_omega Zᵀ Wᵀ

end Signature

end BMSZ.UnitaryFock.Covariant
