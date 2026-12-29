import CombUnipotent.Howe.UnitaryExtension
import CombUnipotent.Classical.Equivariance

/-!
# The two compact invariant theorems on the complexified Howe space

The first matrix algebra acts by precomposition with the adjoint,
the second by postcomposition. On the compact subgroups these are
the two factors of the actual Howe action with the signed trace form.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

def preHowe (W : Type*) [AddCommGroup W] [Module ℂ W] :=
  Set.range fun k : C.compactGroup ↦ (howeAction (k.val, (1 : W ≃ₗ[ℂ] W))).toLinearMap

def postHowe (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Set.range fun k : D.compactGroup ↦ (howeAction ((1 : V ≃ₗ[ℂ] V), k.val)).toLinearMap

def postMatrix (V : Type*) [AddCommGroup V] [Module ℂ V] :
    D.compactMatrices →ₗ[ℝ] End ℂ (V →ₗ[ℂ] W) where
  toFun a := {
    toFun := fun f ↦ a.val.comp f
    map_add' := fun f g ↦ by ext x; exact map_add a.val _ _
    map_smul' := fun r f ↦ by ext x; exact map_smul a.val _ _ }
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

variable [FiniteDimensional ℂ V]

def preMatrix (W : Type*) [AddCommGroup W] [Module ℂ W] :
    C.compactMatrices →ₗ[ℝ] End ℂ (V →ₗ[ℂ] W) where
  toFun a := {
    toFun := fun f ↦ f.comp (matrixStar a).val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  map_add' := by
    intro a b
    rw [C.matrixStar_add]
    ext f x
    exact map_add f _ _
  map_smul' := by
    intro r a
    rw [C.matrixStar_smul]
    ext f x
    exact map_smul (f.restrictScalars ℝ) _ _

theorem preMatrix_one : C.preMatrix W C.compactIdentity = 1 := by
  have h : matrixStar C.compactIdentity = C.compactIdentity :=
    (matrixStar_compact (1 : C.compactGroup)).trans (by rw [inv_one]; rfl)
  ext f x
  change f ((matrixStar C.compactIdentity).val x) = f x
  rw [h]
  rfl

theorem preMatrix_mul (a b : C.compactMatrices) :
    C.preMatrix W (matrixProd a b) = C.preMatrix W a * C.preMatrix W b := by
  ext f x
  change f ((matrixStar (matrixProd a b)).val x) = _
  rw [matrixStar_mul]
  rfl

theorem preMatrix_compact (k : C.compactGroup) :
    C.preMatrix W (compactElement k) = (howeAction (k.val, (1 : W ≃ₗ[ℂ] W))).toLinearMap := by
  ext f x
  change f ((matrixStar (compactElement k)).val x) = _
  rw [matrixStar_compact]
  rfl

variable [FiniteDimensional ℂ W]

theorem preHowe_invariants (hd : C.IsHoweDual D) : QuadraticInvariants (C.preHowe W) := by
  let H := C.howeSpace D hd
  have hu : ∀ k : C.compactGroup, ∀ x y,
      H.h (C.preMatrix W (compactElement k) x) (C.preMatrix W (compactElement k) y) =
        H.h x y := by
    intro k
    rw [preMatrix_compact]
    exact (H.mem_compactGroup.mp
      (C.howeAction_mem_compactGroup D hd k.prop D.compactGroup.one_mem)).2
  have h := matrix_invariants C H (C.preMatrix W) C.preMatrix_one C.preMatrix_mul
    (C.extend_unitary H _ C.preMatrix_one C.preMatrix_mul hu)
  simp_rw [preMatrix_compact] at h
  exact h

theorem postHowe_invariants (hd : C.IsHoweDual D) : QuadraticInvariants (D.postHowe V) := by
  let H := C.howeSpace D hd
  have hu : ∀ k : D.compactGroup, ∀ x y,
      H.h (D.postMatrix V (compactElement k) x) (D.postMatrix V (compactElement k) y) =
        H.h x y := by
    intro k
    exact (H.mem_compactGroup.mp
      (C.howeAction_mem_compactGroup D hd C.compactGroup.one_mem k.prop)).2
  exact matrix_invariants D H (D.postMatrix V) rfl (fun _ _ ↦ rfl)
    (D.extend_unitary H _ rfl (fun _ _ ↦ rfl) hu)

end BMSZ.ClassicalSpace
