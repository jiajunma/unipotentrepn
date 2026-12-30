import CombUnipotent.Howe.HarishEvaluations

/-! # Reversing the second half in the symplectic convention -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open BMSZ.Theory.GoodOscillator

def readingOrder (f : Family) (n : ℕ) : Fin (n/2) → Fin n :=
  if f = .orthogonal then first else last

theorem last_rev (h : Even n) (i : Fin (n/2)) : (last i).rev = first i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,first,last]
  obtain ⟨k,e⟩ := h
  omega

theorem last_read (h : Even n) (H : matrixDiagonal .symplectic n) (i : Fin (n/2)) :
    H.val.val (last i) (last i) = -H.val.val (first i.rev) (first i.rev) := by
  rw [← last_rev h i,classical_diagonal_rev (Or.inr ⟨rfl,h⟩) H.val,neg_neg]

theorem last_spectral (h : Even n) (l : List ℂ) :
    indexWeight .symplectic last l =
      spectral .symplectic n (fun i ↦ -l.getD i.rev.val 0) := by
  ext H
  rw [indexWeight_apply,spectral_apply,← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [Fin.revPerm_apply,last_read h,Fin.rev_rev,mul_neg,neg_mul]

theorem diagonal_rho (hc : classicalSize f n) (H : matrixDiagonal f n) :
    matrixRho f n H = ∑ i, rhoList f n i * H.val.val (first i) (first i) := by
  exact (DFunLike.congr_fun (rho_spectral hc) H).trans (spectral_apply _ H)

theorem first_rho (t : (matrixTriangle .orthogonal (@first n)).torus) :
    (matrixTriangle .orthogonal first).rho t =
      ∑ i, ((n:ℂ)/2 - 1 - i.val) * (matrixTriangle .orthogonal first).coordinates t i := by
  change matrixRho .orthogonal n (diagonalRead _ _ t) = _
  rw [diagonal_rho (Or.inl rfl)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  exact congrArg (· * _) (orthogonal_rho i)

theorem last_rho (h : Even n) (t : (matrixTriangle .symplectic (@last n)).torus) :
    (matrixTriangle .symplectic last).rho t =
      ∑ i, (-1 - (i.val:ℂ)) * (matrixTriangle .symplectic last).coordinates t i := by
  change matrixRho .symplectic n (diagonalRead _ _ t) = _
  rw [diagonal_rho (Or.inr ⟨rfl,h⟩),← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  let H := diagonalRead .symplectic n t
  change rhoList .symplectic n i.rev * H.val.val (first i.rev) (first i.rev) =
    (-1 - (i.val:ℂ)) * H.val.val (last i) (last i)
  rw [last_read h,← symplectic_rho h i,last_rev h]
  simp only [rhoList,first,neg_div,neg_mul_neg]

end BMSZ.Theory.Paper.JAMS.Family
