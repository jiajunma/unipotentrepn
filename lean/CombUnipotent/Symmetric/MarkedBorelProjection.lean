import CombUnipotent.Symmetric.MarkedBorelClassification
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The diagonal projection for a Borel subalgebra in type A -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V)

def readDiagonal : End K V →ₗ[K] (Fin n → K) where
  toFun f i := entry B f i i
  map_add' f g := funext fun i ↦ entry_add B f g i i
  map_smul' c f := funext fun i ↦ entry_smul B f i i c

theorem readDiagonal_apply (f : End K V) (i : Fin n) :
    readDiagonal B f i = entry B f i i := rfl

theorem read_eigenvalue {f : End K V} {i : Fin n} {c : K} (h : f (B i) = c • B i) :
    readDiagonal B f i = c := by
  simp [readDiagonal_apply, entry, h]

theorem diagonal_apply (f : diagonalLie B) (i : Fin n) :
    f.val (B i) = readDiagonal B f.val i • B i := by
  obtain ⟨c, hc⟩ := (mem_diagonal B _).mp f.property i
  rw [read_eigenvalue B hc, hc]

def diagonalEquiv : diagonalLie B ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofBijective ((readDiagonal B).comp (diagonalLie B).incl.toLinearMap) (by
    constructor
    · intro f g (e : readDiagonal B f.val = readDiagonal B g.val)
      apply Subtype.ext
      apply B.ext
      intro i
      rw [diagonal_apply, diagonal_apply, e]
    · intro c
      let f := B.constr K (fun i ↦ c i • B i)
      have hf (i : Fin n) : f (B i) = c i • B i := B.constr_basis K _ i
      exact ⟨⟨f, fun i ↦ ⟨_, hf i⟩⟩, funext fun i ↦ read_eigenvalue B (hf i)⟩)

theorem diagonalEquiv_apply (f : diagonalLie B) (i : Fin n) :
    diagonalEquiv B f i = entry B f.val i i := rfl

theorem diagonalEquiv_symm_apply (c : Fin n → K) (i : Fin n) :
    ((diagonalEquiv B).symm c).val (B i) = c i • B i := by
  rw [diagonal_apply]
  exact congrArg (fun z : Fin n → K ↦ z i • B i) ((diagonalEquiv B).apply_symm_apply c)

variable (a : Equiv.Perm (Fin n))

def projection : triangular B a →ₗ[K] diagonalLie B :=
  (diagonalEquiv B).symm.toLinearMap.comp
    ((readDiagonal B).comp (triangular B a).incl.toLinearMap)

theorem projection_apply (f : triangular B a) (i : Fin n) :
    (projection B a f).val (B i) = entry B f.val i i • B i :=
  diagonalEquiv_symm_apply B (readDiagonal B f.val) i

theorem projection_fixes (d : diagonalLie B) :
    projection B a (LieSubalgebra.inclusion (diagonal_le B a) d) = d :=
  (diagonalEquiv B).symm_apply_apply d

theorem projection_onto : Function.Surjective (projection B a) :=
  fun d ↦ ⟨_, projection_fixes B a d⟩

theorem projection_zero_iff (f : triangular B a) :
    projection B a f = 0 ↔ ∀ i, entry B f.val i i = 0 := by
  constructor
  · intro h i
    have e := projection_apply B a f i
    rw [h] at e
    exact (smul_eq_zero.mp e.symm).resolve_right (B.ne_zero i)
  · intro h
    apply Subtype.ext
    apply B.ext
    intro i
    rw [projection_apply, h, zero_smul]
    rfl

theorem projection_bracket (f g : triangular B a) : projection B a ⁅f, g⁆ = 0 := by
  rw [projection_zero_iff]
  intro i
  have hf : Above B a 0 f.val := f.property
  exact hf.lie_succ (g := g.val) g.property i i (by omega)

end BMSZ.Counting.Symmetric.Marked.Cartan
