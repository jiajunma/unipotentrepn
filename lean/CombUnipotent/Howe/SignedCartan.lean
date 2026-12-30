import CombUnipotent.Howe.JointAdapted
import CombUnipotent.Theory.JAMSSlotProbes
import CombUnipotent.Theory.JAMSNeutralFunctional
import CombUnipotent.Theory.JAMSMatrixRoots

/-! # The entire complex Cartan dual in the first half of the defining space -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

/-- The diagonal with entries one and minus one in the chosen pair. -/
def probe (f : Family) (i : Fin n) : matrixDiagonal f n :=
  ⟨⟨Matrix.diagonal (slotProbe i),diagonal_skew_of_rev (slotProbe_rev i)⟩,
    Matrix.isDiag_diagonal _⟩

theorem probe_apply (i j : Fin n) :
    (probe f i).val.val j j = slotProbe i j := Matrix.diagonal_apply_eq ..

theorem first_ne_rev (i j : Fin (n/2)) : first i ≠ (first j).rev := by
  simp only [first,ne_eq,Fin.ext_iff,Fin.val_rev]
  omega

theorem leading_probe (i j : Fin (n/2)) :
    (probe f (first i)).val.val (first j) (first j) = if j = i then 1 else 0 := by
  simp [probe_apply,slotProbe,first_ne_rev,first_injective.eq_iff]

theorem leading_separates (hc : classicalSize f n) {H K : matrixDiagonal f n}
    (he : ∀ i : Fin (n/2), H.val.val (first i) (first i) =
      K.val.val (first i) (first i)) : H = K := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val < n/2
    · exact he ⟨i.val,hi⟩
    by_cases hr : i.rev.val < n/2
    · have h : H.val.val i.rev i.rev = K.val.val i.rev i.rev := he ⟨i.rev.val,hr⟩
      rw [classical_diagonal_rev hc,classical_diagonal_rev hc] at h
      exact neg_injective h
    have e : i.rev = i := Fin.ext (by rw [Fin.val_rev] at hr ⊢;omega)
    have a := classical_diagonal_rev hc H.val i
    have b := classical_diagonal_rev hc K.val i
    rw [e] at a b
    linear_combination (1/2 : ℂ) * a - (1/2 : ℂ) * b
  exact ((show H.val.val.IsDiag from H.prop) hij).trans
    (show K.val.val i j = 0 from (show K.val.val.IsDiag from K.prop) hij).symm

/-- Complex spectral coordinates, without integrality or regularity conditions. -/
def spectral (f : Family) (n : ℕ) (l : Fin (n/2) → ℂ) : Dual ℂ (matrixDiagonal f n) :=
  ∑ i, l i • cartanCoordinate f (first i)

theorem spectral_apply (l : Fin (n/2) → ℂ) (H : matrixDiagonal f n) :
    spectral f n l H = ∑ i, l i * H.val.val (first i) (first i) := by
  rw [spectral,LinearMap.sum_apply]
  rfl

theorem spectral_probe (l : Fin (n/2) → ℂ) (i : Fin (n/2)) :
    spectral f n l (probe f (first i)) = l i := by
  simp [spectral_apply,leading_probe]

theorem spectral_all (hc : classicalSize f n) (μ : Dual ℂ (matrixDiagonal f n)) :
    spectral f n (fun i ↦ μ (probe f (first i))) = μ := by
  ext H
  have h : ∑ i : Fin (n/2), H.val.val (first i) (first i) • probe f (first i) = H := by
    apply leading_separates hc
    intro j
    change cartanCoordinate f (first j) _ = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change ∑ i : Fin (n/2), H.val.val (first i) (first i) *
      (probe f (first i)).val.val (first j) (first j) = _
    simp [leading_probe]
  rw [spectral_apply]
  conv => rhs; rw [← h,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

end BMSZ.Theory.Paper.JAMS.Family
