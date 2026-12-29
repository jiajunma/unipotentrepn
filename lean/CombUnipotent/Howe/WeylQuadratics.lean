import CombUnipotent.Howe.WeylCompact

/-!
# Quadratic generation for the two full compact forms

Apply the compact matrix invariant theorem with the new compact
forms on the factors and the signed Howe space on the rectangle.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem pre_positive_invariants (hd : C.IsHoweDual D) :
    QuadraticInvariants ((positive C).preHowe W) := by
  let H := C.howeSpace D hd
  let A := positive C
  have hu : ∀ k : A.compactGroup, ∀ f g,
      H.h (A.preMatrix W (compactElement k) f) (A.preMatrix W (compactElement k) g) =
        H.h f g := by
    intro k
    rw [preMatrix_compact]
    exact C.positive_isometry D hd k.prop (positive D).compactGroup.one_mem
  have h := matrix_invariants A H (A.preMatrix W) A.preMatrix_one A.preMatrix_mul
    (A.extend_unitary H _ A.preMatrix_one A.preMatrix_mul hu)
  simp_rw [preMatrix_compact] at h
  exact h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem post_compact_eq (k : D.compactGroup) :
    D.postMatrix V (compactElement k) =
      (howeAction ((1 : V ≃ₗ[ℂ] V), k.val)).toLinearMap := by
  ext f x
  rfl

theorem post_positive_invariants (hd : C.IsHoweDual D) :
    QuadraticInvariants ((positive D).postHowe V) := by
  let H := C.howeSpace D hd
  let A := positive D
  have hu : ∀ k : A.compactGroup, ∀ f g,
      H.h (A.postMatrix V (compactElement k) f) (A.postMatrix V (compactElement k) g) =
        H.h f g := by
    intro k
    rw [post_compact_eq]
    exact C.positive_isometry D (a := 1) (b := k.val) hd (positive C).compactGroup.one_mem k.prop
  have h := matrix_invariants A H (A.postMatrix V) rfl (fun _ _ ↦ rfl)
    (A.extend_unitary H _ rfl (fun _ _ ↦ rfl) hu)
  simp_rw [post_compact_eq] at h
  exact h

omit [FiniteDimensional ℂ W] in
theorem pre_positive_preserves (g) (h : g ∈ (positive C).preHowe W) :
    Function.Surjective g ∧ ∀ x y, C.homB D (g x) (g y) = C.homB D x y := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨(howeAction _).surjective,C.homB_howeAction D (a := k.val) (b := 1)
    k.prop.1.1 D.isometryGroup.one_mem⟩

omit [FiniteDimensional ℂ W] in
theorem post_positive_preserves (g) (h : g ∈ (positive D).postHowe V) :
    Function.Surjective g ∧ ∀ x y, C.homB D (g x) (g y) = C.homB D x y := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨(howeAction _).surjective,C.homB_howeAction D (a := 1) (b := k.val)
    C.isometryGroup.one_mem k.prop.1.1⟩

end BMSZ.ClassicalSpace
