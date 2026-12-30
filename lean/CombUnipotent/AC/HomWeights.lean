import CombUnipotent.Howe.WeylListTrace
import CombUnipotent.Howe.HarishCoefficient
import CombUnipotent.AC.HomMatrix

/-!
# The two-sided highest coefficient in type A coordinates

The parameter is shifted. On a right or left diagonal letter the
coefficient sees the parameter less the half sum of positive roots.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Theory.Paper.JAMS.Family Theory.CentralTrace Module
open BMSZ.Counting.Continuation.AV

variable {n : ℕ}

abbrev Center (n : ℕ) := Subalgebra.center ℂ (Family.linear.U n)

def halfRoot (n : ℕ) (i : Fin n) : ℂ := (Family.linear.twiceRho n i.val : ℂ) / 2

def spectralWeight (l : Fin n → ℂ) : Dual ℂ (matrixDiagonal .linear n) :=
  ∑ i, l i • cartanCoordinate .linear i

def charAt (l : Fin n → ℂ) : Center n →ₐ[ℂ] ℂ :=
  (matrixRoots .linear n).canonical.χ (spectralWeight l)

def topAt (l : Fin n → ℂ) : Dual ℂ (Family.linear.U n) :=
  vermaValue (spectralWeight l)

theorem charAt_list {l : List ℤ} (hl : l.length = n) :
    charAt (fun i : Fin n ↦ (l.getD i.val 0 : ℂ) / 2) = linearChar n l :=
  linear_list_character hl

theorem spectral_apply (l : Fin n → ℂ) (H : matrixDiagonal .linear n) :
    spectralWeight l H = ∑ i, l i * H.val.val i i := by
  let d : (matrixFlag .linear n).h := H
  change (∑ i, l i • cartanCoordinate .linear i) d = _
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ rfl)

theorem diagonal_weight (l : Fin n → ℂ) (H : matrixDiagonal .linear n) :
    (spectralWeight l - matrixRho .linear n) H =
      ∑ i, (l i - halfRoot n i) * H.val.val i i := by
  change spectralWeight l H - (matrixRoots .linear n).rho H = _
  rw [linear_matrix_rho,spectral_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold halfRoot
  ring

theorem diagonal_entry (i : Fin n) : (linearCoordinate i).val = entry i i := by
  apply Subtype.ext
  change Matrix.diagonal _ = Matrix.single i i (1 : ℂ)
  ext j k
  by_cases h : j = k
  · subst k
    simp [Matrix.single_apply,eq_comm]
  simp [Matrix.diagonal_apply_ne _ h,Matrix.single_apply]
  grind

theorem diagonal_value (l : Fin n → ℂ) (i : Fin n) :
    (spectralWeight l - matrixRho .linear n) (linearCoordinate i) =
      l i - halfRoot n i := by
  rw [diagonal_weight]
  simp [linearCoordinate]

theorem top_one (l : Fin n → ℂ) : topAt l 1 = 1 := vermaValue_one _

theorem top_center (l : Fin n → ℂ) (z : Center n) : topAt l z.val = charAt l z :=
  vermaValue_central _ z

theorem top_upper (l : Fin n → ℂ) (x : Family.linear.U n)
    {i j : Fin n} (h : i < j) : topAt l (x * generator i j) = 0 := by
  apply vermaValue_upper
  intro a b hab
  change Matrix.single i j (1 : ℂ) a b = 0
  rw [Matrix.single_apply, ite_eq_right]
  rintro ⟨rfl,rfl⟩
  exact h.not_ge hab

theorem top_lower (l : Fin n → ℂ) (x : Family.linear.U n)
    {i j : Fin n} (h : j < i) : topAt l (generator i j * x) = 0 := by
  apply vermaValue_lower
  intro a b hab
  change Matrix.single i j (1 : ℂ) a b = 0
  rw [Matrix.single_apply, ite_eq_right]
  rintro ⟨rfl,rfl⟩
  exact h.not_ge hab

theorem top_right (l : Fin n → ℂ) (x : Family.linear.U n) (i : Fin n) :
    topAt l (x * generator i i) = (l i - halfRoot n i) * topAt l x := by
  have h := vermaValue_right (spectralWeight l) (linearCoordinate i) x
  rw [diagonal_entry,diagonal_value] at h
  exact h

theorem top_left (l : Fin n → ℂ) (x : Family.linear.U n) (i : Fin n) :
    topAt l (generator i i * x) = (l i - halfRoot n i) * topAt l x := by
  have h := vermaValue_left (spectralWeight l) (linearCoordinate i) x
  rw [diagonal_entry,diagonal_value] at h
  exact h

end BMSZ.AC.TypeA
