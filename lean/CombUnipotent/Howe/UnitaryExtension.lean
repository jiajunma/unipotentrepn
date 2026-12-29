import CombUnipotent.Howe.Homogeneous
import CombUnipotent.Howe.ComplexSpan

/-!
# Extending compact unitarity by the real span

For a representation of the real matrix algebra it suffices to
check unitarity on the actual compact action. Inversion there agrees
with the matrix adjoint and both sides extend real-linearly.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

theorem compactElement_span (a : C.compactMatrices) :
    a ∈ Submodule.span ℝ (Set.range (compactElement (C := C))) := by
  let S := Submodule.span ℝ (Set.range (compactElement (C := C)))
  have h : a.val ∈ S.map C.compactMatrices.subtype := by
    unfold S
    rw [Submodule.map_span, ← Set.range_comp]
    change a.val ∈ C.compactSpan
    rw [C.compact_linear_span]
    exact a.prop
  obtain ⟨b, hb, he⟩ := h
  exact (show b = a from Subtype.ext he) ▸ hb

theorem matrixStar_add (a b : C.compactMatrices) :
    matrixStar (a + b) = matrixStar a + matrixStar b :=
  Subtype.ext (map_add (C.bilAdjoint C) a.val b.val)

theorem matrixStar_smul (r : ℝ) (a : C.compactMatrices) :
    matrixStar (r • a) = r • matrixStar a :=
  Subtype.ext (map_smul ((C.bilAdjoint C).restrictScalars ℝ) r a.val)

theorem compactElement_mul (k g : C.compactGroup) :
    compactElement (k*g) = matrixProd (compactElement k) (compactElement g) := rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (H : ClassicalSpace E)
  (X : C.compactMatrices →ₗ[ℝ] End ℂ E)

theorem extend_unitary (h1 : X C.compactIdentity = 1)
    (hm : ∀ a b, X (matrixProd a b) = X a * X b)
    (hu : ∀ k : C.compactGroup, ∀ x y,
      H.h (X (compactElement k) x) (X (compactElement k) y) = H.h x y)
    (a : C.compactMatrices) (x y : E) :
    H.h (X a x) y = H.h x (X (matrixStar a) y) := by
  have h := C.compactElement_span a
  induction h using Submodule.span_induction with
  | mem a h =>
    obtain ⟨k, rfl⟩ := h
    have e : X (compactElement k) (X (compactElement k⁻¹) y) = y := by
      rw [← mul_apply_eq_comp, ← hm, ← C.compactElement_mul, mul_inv_cancel]
      change X C.compactIdentity y = y
      rw [h1, one_apply_eq_self]
    rw [matrixStar_compact]
    exact (congrArg (H.h (X (compactElement k) x)) e.symm).trans (hu k x _)
  | zero =>
    have e : matrixStar (C := C) 0 = 0 := Subtype.ext (map_zero (C.bilAdjoint C))
    simp [e, ClassicalSpace.h]
  | add a b _ _ ha hb =>
    rw [C.matrixStar_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    unfold ClassicalSpace.h at *
    rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
  | smul r a _ ha =>
    rw [C.matrixStar_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    have he (v : E) : H.J (r • v) = r • H.J v := by
      rw [← IsScalarTower.algebraMap_smul ℂ, map_smulₛₗ]
      simp
    unfold ClassicalSpace.h at ha ⊢
    rw [he]
    simpa using congrArg (r • ·) ha

end BMSZ.ClassicalSpace
