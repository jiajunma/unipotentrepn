import CombUnipotent.Howe.HarishTriangle

/-! # Matrix coefficients on both sides of the shifted Verma relations -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open BMSZ.Theory.GoodOscillator

def matrixRho (f : Family) (n : ℕ) : Dual ℂ (matrixDiagonal f n) :=
  (matrixRoots f n).rho

variable (μ : Dual ℂ (matrixDiagonal f n))

def vermaValue : Dual ℂ (f.U n) :=
  (matrixRoots f n).highestCoefficient (Basis.ofVectorSpace ℂ (matrixUpper f n)) μ

theorem vermaValue_one : vermaValue μ 1 = 1 :=
  (matrixRoots f n).coefficient_one _ _

theorem vermaValue_upper {x : f.Lie n} (h : Upper x.val) (u : f.U n) :
    vermaValue μ (u * ι ℂ x) = 0 := by
  let y : matrixUpper f n := ⟨x,(upper_iff_entries _).mpr (fun i j e ↦ h i j e.le)⟩
  have hd : upperProjection f n y = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change Matrix.diagonal (Matrix.diag x.val) = 0
    rw [show Matrix.diag x.val = 0 from funext (fun i ↦ h i i le_rfl)]
    exact Matrix.diagonal_zero
  have ht : vermaValue μ (u * ι ℂ x) =
      vermaValue μ u * (μ - matrixRho f n) (upperProjection f n y) :=
    (matrixRoots f n).top_borel _ μ u y
  rw [ht,hd,map_zero,mul_zero]

theorem vermaValue_lower {x : f.Lie n} (h : Lower x.val) (u : f.U n) :
    vermaValue μ (ι ℂ x * u) = 0 :=
  (matrixRoots f n).top_lower_span _ μ ((lower_span_iff x).mpr h) u

theorem vermaValue_right (H : matrixDiagonal f n) (u : f.U n) :
    vermaValue μ (u * ι ℂ H.val) = (μ - matrixRho f n) H * vermaValue μ u := by
  have ht : vermaValue μ (u * ι ℂ H.val) =
      vermaValue μ u * (μ - matrixRho f n)
        (upperProjection f n ⟨H.val,diagonal_le_upper f n H.prop⟩) :=
    (matrixRoots f n).top_borel _ μ u ((matrixFlag f n).intoBorel H)
  rw [ht,upperProjection_fixes,mul_comm]

theorem vermaValue_left (H : matrixDiagonal f n) (u : f.U n) :
    vermaValue μ (ι ℂ H.val * u) = (μ - matrixRho f n) H * vermaValue μ u :=
  (matrixRoots f n).top_left_cartan _ μ H u

theorem vermaValue_central (z : Subalgebra.center ℂ (f.U n)) :
    vermaValue μ z.val = (matrixRoots f n).canonical.χ μ z :=
  (matrixRoots f n).top_central _ μ (matrixRoots f n).canonical z

end BMSZ.Theory.Paper.JAMS.Family
