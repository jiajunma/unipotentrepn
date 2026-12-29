import CombUnipotent.Howe.CompactShift

/-!
# A Euclidean parameter space with isometric right translations

Measure a matrix by the sum of the squared lengths of the images of a
basis under its adjoint. This convention gives orthogonal right
translations for the substitution action used by the moment map.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

def matrixProd (a b : C.compactMatrices) : C.compactMatrices :=
  ⟨a.val * b.val, compactMatrices_mul a.prop b.prop⟩

def compactElement (k : C.compactGroup) : C.compactMatrices :=
  ⟨k.val.toLinearMap, compact_in_matrices k⟩

variable [FiniteDimensional ℂ V]

def matrixStar (a : C.compactMatrices) : C.compactMatrices :=
  ⟨C.bilAdjoint C a.val, compactMatrices_adjoint a.prop⟩

theorem matrixStar_mul (a b : C.compactMatrices) :
    matrixStar (matrixProd a b) = matrixProd (matrixStar b) (matrixStar a) := by
  apply Subtype.ext
  symm
  apply C.bilAdjoint_unique C
  intro x y
  change C.B (a.val (b.val x)) y = C.B x (C.bilAdjoint C b.val (C.bilAdjoint C a.val y))
  rw [C.bilAdjoint_spec, C.bilAdjoint_spec]

theorem matrixStar_compact (k : C.compactGroup) :
    matrixStar (compactElement k) = compactElement k⁻¹ := by
  apply Subtype.ext
  symm
  apply C.bilAdjoint_unique C
  intro x y
  change C.B (k.val x) y = C.B x (k.val.symm y)
  exact (congrArg (C.B (k.val x)) (k.val.apply_symm_apply y)).symm.trans
    (k.prop.1.1 x (k.val.symm y))

theorem matrixStar_injective : Function.Injective (matrixStar (C := C)) := by
  intro a b h
  apply Subtype.ext
  have he : C.bilAdjoint C a.val = C.bilAdjoint C b.val := congrArg Subtype.val h
  ext x
  refine sub_eq_zero.mp (C.nondegenerate.1 _ fun y ↦ ?_)
  rw [LinearMap.BilinForm.sub_left, ← C.bilAdjoint_spec C, ← C.bilAdjoint_spec C,
    he, sub_self]

variable (C)

def matrixPair (a b : C.compactMatrices) : ℝ :=
  ∑ i, (C.h ((matrixStar a).val (Module.finBasis ℂ V i))
    ((matrixStar b).val (Module.finBasis ℂ V i))).re

theorem matrixPair_nonneg (a : C.compactMatrices) : 0 ≤ C.matrixPair a a := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : (matrixStar a).val (Module.finBasis ℂ V i) = 0
  · simp [h, ClassicalSpace.h]
  exact (C.h_pos h).le

theorem matrixPair_definite (a : C.compactMatrices) (h : C.matrixPair a a = 0) : a = 0 := by
  apply matrixStar_injective
  apply Subtype.ext
  have he : (matrixStar (C := C) 0).val = 0 := map_zero (C.bilAdjoint C)
  rw [he]
  apply (Module.finBasis ℂ V).ext
  intro i
  by_contra hi
  have hp : 0 < C.matrixPair a a := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, C.h_pos hi⟩
    by_cases hj : (matrixStar a).val (Module.finBasis ℂ V j) = 0
    · simp [hj, ClassicalSpace.h]
    exact (C.h_pos hj).le
  exact hp.ne' h

@[instance_reducible]
def matrixInner : InnerProductSpace.Core ℝ C.compactMatrices where
  inner := C.matrixPair
  conj_inner_symm a b := by
    change C.matrixPair b a = C.matrixPair a b
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← C.h_conj, Complex.conj_re]
  re_inner_nonneg := C.matrixPair_nonneg
  add_left a b c := by
    simp [matrixPair, matrixStar, h, Finset.sum_add_distrib]
  smul_left a b t := by
    change C.matrixPair (t • a) b = t * C.matrixPair a b
    simp [matrixPair, matrixStar, h, Finset.mul_sum]
  definite := C.matrixPair_definite

def rightCompact (k : C.compactGroup) : C.compactMatrices ≃ₗ[ℝ] C.compactMatrices where
  toFun a := matrixProd a (compactElement k)
  invFun a := matrixProd a (compactElement k⁻¹)
  left_inv a := by
    apply Subtype.ext
    ext x
    exact congrArg a.val (k.val.apply_symm_apply x)
  right_inv a := by
    apply Subtype.ext
    ext x
    exact congrArg a.val (k.val.symm_apply_apply x)
  map_add' a b := Subtype.ext (add_mul a.val b.val k.val.toLinearMap)
  map_smul' t a := Subtype.ext (smul_mul_assoc t a.val k.val.toLinearMap)

theorem matrixPair_right (k : C.compactGroup) (a b : C.compactMatrices) :
    C.matrixPair (C.rightCompact k a) (C.rightCompact k b) = C.matrixPair a b := by
  unfold matrixPair
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (C.h ((matrixStar (matrixProd a (compactElement k))).val _)
    ((matrixStar (matrixProd b (compactElement k))).val _)).re = _
  rw [matrixStar_mul, matrixStar_mul, matrixStar_compact]
  exact congrArg Complex.re ((C.mem_compactGroup.mp (k⁻¹).prop).2 _ _)

end BMSZ.ClassicalSpace
