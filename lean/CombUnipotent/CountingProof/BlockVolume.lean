import CombUnipotent.CountingProof.VolumeProduct
import CombUnipotent.Orbit.TopChange
import CombUnipotent.CountingProof.DualSummands

/-! # Block determinants and the normalized wedge in (6.13)
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open BMSZ.Orbit.Orientation Equiv
open scoped Classical

theorem joint_det {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {m n : ℕ}
    (a : Basis (Fin m) ℂ V) (b : Basis (Fin n) ℂ W)
    (c : Basis (Fin m) ℂ V) (d : Basis (Fin n) ℂ W) :
    (Standard.jointBasis a b).det (Standard.jointBasis c d) = a.det c * b.det d := by
  let f := (a.equiv c (Equiv.refl _)).toLinearMap
  let g := (b.equiv d (Equiv.refl _)).toLinearMap
  have he : LinearMap.prodMap f g ∘ Standard.jointBasis a b =
      ⇑(Standard.jointBasis c d) := by
    funext i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    cases j with
    | inl j =>
      change LinearMap.prodMap f g (Standard.jointBasis a b (j.castAdd n)) =
        Standard.jointBasis c d (j.castAdd n)
      simp [Standard.joint_left, f, g]
    | inr j =>
      change LinearMap.prodMap f g (Standard.jointBasis a b (Fin.natAdd m j)) =
        Standard.jointBasis c d (Fin.natAdd m j)
      simp [Standard.joint_right, f, g]
  rw [← he, Basis.det_comp, Basis.det_self, mul_one, LinearMap.det_prodMap]
  exact congrArg₂ (· * ·) (basis_sign a c) (basis_sign b d)


variable {n : ℕ} {f : Roots.Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {r s : ℕ}

/-- A top wedge is represented by a tuple, evaluated against alternating forms. -/
def blockGram (D : Model n f V) (x : Fin r → V) : Square r :=
  Matrix.of fun i j ↦ D.B (x i) (x j)

/-- Allow a residual line in the good block. Both restrictions use the
corrected reversed top pairing. -/
theorem block_top (A : Triple D) (ho : formKind f = .orthogonal)
    (hr : Even r) (x : Fin r → V) (y : Fin s → V)
    (hx : ∀ i, x i ∈ badBlock A) (hy : ∀ i, y i ∈ goodBlock A) :
    top (blockGram D (Fin.append x y)) = top (blockGram D x) * top (blockGram D y) := by
  rw [← split hr _ _ finSumFinEquiv.symm]
  congr 1
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have hxy (i j) : D.B (x i) (y j) = 0 := block_orthogonal A (hx i) (hy j)
  have hyx (i j) : D.B (y j) (x i) = 0 := ((D.orthogonal ho).2.eq _ _).trans (hxy i j)
  cases i <;> cases j <;> simp [blockGram, Fin.append_left, Fin.append_right, hxy, hyx]

end BMSZ.Counting.DualGroup
