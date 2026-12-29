import CombUnipotent.CountingProof.DualCartanFrame
import CombUnipotent.CountingProof.VolumeProduct

/-! # Skew diagonal operators and a joined eigenbasis
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem skew_by_basis {ι : Type*} (B : LinearMap.BilinForm ℂ V) (a : Basis ι ℂ V) (z : ι → ℤ) (h : ∀ i j, B (a i) (a j) ≠ 0 → z j = -z i) :
  B.IsSkewAdjoint (a.constr ℂ (fun i ↦ (z i : ℂ) • a i)) := by
  set X : Module.End ℂ V := a.constr ℂ (fun i ↦ (z i : ℂ) • a i)
  have hX (i : ι) : X (a i) = (z i : ℂ) • a i := by
    simp [X]
  have hsum : B.comp X LinearMap.id + B.comp LinearMap.id X = 0 := by
    apply a.ext
    intro i
    apply a.ext
    intro j
    change B (X (a i)) (a j) + B (a i) (X (a j)) = 0
    rw [hX, hX, map_smul, LinearMap.smul_apply, map_smul]
    by_cases hb : B (a i) (a j) = 0
    · simp [hb]
    · rw [h i j hb, Int.cast_neg, neg_smul, add_neg_cancel]
  intro x y
  change B (X x) y = B x (-(X y))
  rw [map_neg, ← add_eq_zero_iff_eq_neg]
  exact LinearMap.congr_fun (LinearMap.congr_fun hsum x) y

theorem paired_opposite {n d : ℕ} (B : LinearMap.BilinForm ℂ V) (a : Basis (Paired n d) ℂ V) (ε : ℂ) (ha : ∀ i j, B (a i) (a j) = standardGram ε i j) (z : Fin n → ℤ) :
  ∀ i j, B (a i) (a j) ≠ 0 → pairedWeight z j = -pairedWeight z i := by
  intro i j hB
  by_cases h : partner i = j
  · subst j
    exact pairedWeight_partner z i
  · exfalso
    apply hB
    rw [ha i j]
    simp [standardGram, h]

theorem joined_eigenvectors {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {m n : ℕ} (T : End ℂ V) (e : (U × W) ≃ₗ[ℂ] V) (a : Basis (Fin m) ℂ U) (b : Basis (Fin n) ℂ W) (x : Fin m → ℤ) (y : Fin n → ℤ) (ha : ∀ i, T (e (a i, 0)) = (x i : ℂ) • e (a i, 0)) (hb : ∀ j, T (e (0, b j)) = (y j : ℂ) • e (0, b j)) :
  ∀ k, T (((Standard.jointBasis a b).map e) k) = ((Fin.append x y : Fin (m+n) → ℤ) k : ℂ) • (((Standard.jointBasis a b).map e) k) := by
  intro k
  obtain ⟨ij, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective k
  rcases ij with i | j
  · change T (((Standard.jointBasis a b).map e) (i.castAdd n)) =
      ((Fin.append x y : Fin (m+n) → ℤ) (i.castAdd n) : ℂ) • (((Standard.jointBasis a b).map e) (i.castAdd n))
    simpa only [Basis.map_apply, Standard.joint_left, Fin.append_left] using ha i
  · change T (((Standard.jointBasis a b).map e) (Fin.natAdd m j)) =
      ((Fin.append x y : Fin (m+n) → ℤ) (Fin.natAdd m j) : ℂ) • (((Standard.jointBasis a b).map e) (Fin.natAdd m j))
    simpa only [Basis.map_apply, Standard.joint_right, Fin.append_right] using hb j

end BMSZ.Counting.DualGroup
