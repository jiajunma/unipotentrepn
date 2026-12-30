import CombUnipotent.Howe.SignedPermutation

/-! # A reflected pair or a central column supplies a change of sign -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

def signChange {r : ℕ} (i : Fin r) (l : Fin r → ℂ) (j : Fin r) : ℂ :=
  if j = i then -l j else l j

theorem single_coordinate_reflection (hc : classicalSize f n) {i : Fin (n/2)} {j : Fin n}
    (hs : (first i,j) ∈ classicalSlots f n) (c : ℂ)
    (e : ∀ H : matrixDiagonal f n, entryWeight f (first i) j H =
      c * H.val.val (first i) (first i)) (l : Fin (n/2) → ℂ) :
    matrixCharacter f n l = matrixCharacter f n (signChange i l) := by
  let α := entryWeight f (first i) j
  let H : matrixDiagonal f n := (matrixRoots f n).coroot α
  have ha : α ∈ (matrixRoots f n).positive := positive_of_slot hc hs
  obtain ⟨a,ha'⟩ := coroot_entries hc ha
  have h (k : Fin (n/2)) : H.val.val (first k) (first k) =
      a * (c * (if i = k then 1 else 0)) := by
    refine (ha' (first k)).trans ?_
    unfold α
    rw [e,leading_probe]
  have hp : c * H.val.val (first i) (first i) = 2 := (e H).symm.trans
    ((matrixRoots f n).pair _ ha)
  rw [h,ite_eq_left rfl,mul_one] at hp
  have hv : spectral f n l H * c = 2 * l i := by
    rw [spectral_apply]
    simp only [h,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    linear_combination l i * hp
  refine (slot_reflect hc hs (spectral f n l)).trans ?_
  apply congrArg (matrixRoots f n).canonical.χ
  apply probe_ext hc
  intro k
  change spectral f n l (probe f (first k)) - spectral f n l H *
    entryWeight f (first i) j (probe f (first k)) = _
  rw [e,leading_probe,spectral_probe,spectral_probe,← mul_assoc,hv]
  by_cases hik : i = k
  · subst k
    simp [signChange]
    ring
  simp [signChange,hik,Ne.symm hik]

theorem symplectic_spectral_sign (hn : Even n) (i : Fin (n/2)) (l : Fin (n/2) → ℂ) :
    matrixCharacter .symplectic n l = matrixCharacter .symplectic n (signChange i l) := by
  have hc : classicalSize .symplectic n := Or.inr ⟨rfl,hn⟩
  have h : first i < (first i).rev := by simp only [first,Fin.lt_def,Fin.val_rev];omega
  apply single_coordinate_reflection hc ((mem_classicalSlots _ _).mpr
    ⟨h,Or.inr ⟨rfl,rfl⟩⟩) 2
  intro H
  change H.val.val (first i) (first i) - H.val.val (first i).rev (first i).rev = _
  rw [classical_diagonal_rev hc]
  ring

theorem odd_spectral_sign (hn : Odd n) (i : Fin (n/2)) (l : Fin (n/2) → ℂ) :
    matrixCharacter .orthogonal n l = matrixCharacter .orthogonal n (signChange i l) := by
  have hc : classicalSize .orthogonal n := Or.inl rfl
  obtain ⟨k,hk⟩ := hn
  let j : Fin n := ⟨k,by omega⟩
  have hj : j.rev = j := Fin.ext (by simp only [Fin.val_rev,j];omega)
  have h : first i < j ∧ j < (first i).rev := by
    simp only [first,j,Fin.lt_def,Fin.val_rev]
    omega
  apply single_coordinate_reflection hc ((mem_classicalSlots _ _).mpr
    ⟨h.1,Or.inl h.2⟩) 1
  intro H
  have hz := classical_diagonal_rev hc H.val j
  rw [hj] at hz
  change H.val.val (first i) (first i) - H.val.val j j = _
  linear_combination (-1/2 : ℂ) * hz

end BMSZ.Theory.Paper.JAMS.Family
