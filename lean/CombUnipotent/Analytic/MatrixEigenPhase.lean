import CombUnipotent.Analytic.UnitDifferential
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.MatrixPrincipalString
import CombUnipotent.Analytic.MatrixDiagonalCriterion

/-! # The exponential action on vectors and Jordan weights -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_phase_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι
    → ℂ) {a : ℂ} (hv : Matrix.toLin' X v = a • v) :
    Matrix.toLin' (NormedSpace.exp X) v = Complex.exp a • v := by
  let B : Matrix ι ι ℂ := Matrix.of (fun i _ ↦ v i)
  have hB : X * B = a • B := by
    ext i j
    have hi := congrFun hv i
    change (∑ k, X i k * v k) = a * v i at hi
    change (∑ k, X i k * v k) = a * v i
    exact hi
  have hexp : NormedSpace.exp X * B = Complex.exp a • B :=
    regular_eigen_exp hB
  funext i
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) hexp
  change (∑ k, (NormedSpace.exp X) i k * v k) = Complex.exp a * v i at hi
  change (∑ k, (NormedSpace.exp X) i k * v k) = Complex.exp a * v i
  exact hi

theorem matrix_phase_neutral {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι →
    ℂ) {a : ℂ} (hv : Matrix.toLin' X v = a • v) :
    Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) X).val v = Complex.exp (π * Complex.I *
      a) • v := by
  classical
  let Y : Matrix ι ι ℂ := (π * Complex.I : ℂ) • X
  let B : Matrix ι ι ℂ := Matrix.of (fun i _ ↦ v i)
  have hYB : Y * B = (π * Complex.I * a) • B := by
    apply Matrix.ext
    intro i j
    have hi := congrFun hv i
    change (∑ k, X i k * v k) = a * v i at hi
    change (∑ k, Y i k * v k) = (π * Complex.I * a) * v i
    calc
      (∑ k, Y i k * v k) =
          ∑ k, (π * Complex.I : ℂ) * (X i k * v k) := by
        apply Finset.sum_congr rfl
        intro k _
        change ((π * Complex.I : ℂ) * X i k) * v k =
          (π * Complex.I : ℂ) * (X i k * v k)
        ring
      _ = (π * Complex.I : ℂ) * (∑ k, X i k * v k) := by
        rw [← Finset.mul_sum]
      _ = (π * Complex.I : ℂ) * (a * v i) := by rw [hi]
      _ = (π * Complex.I * a) * v i := by ring
  have hexp := regular_eigen_exp hYB
  change Matrix.toLin' (NormedSpace.exp Y) v =
    Complex.exp (π * Complex.I * a) • v
  funext i
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M i i) hexp
  change (∑ k, (NormedSpace.exp Y) i k * v k) =
    Complex.exp (π * Complex.I * a) * v i at hentry
  exact hentry

theorem matrix_phase_string (i : ℕ) (j : Fin (i+1)) :
    Complex.exp (π * Complex.I * (twice j : ℂ)) = (-1 : ℂ)^i := by
  rw [← matrix_string_diagonal i j, matrix_standard_phase, matrix_length_sign]
  rw [pow_succ, pow_succ]
  simp

theorem matrix_phase_on_string {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι →
    ℂ) (n : ℕ) (j : Fin (n+1)) (hv : Matrix.toLin' X v = (twice j : ℂ) • v) :
    Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) X).val v = (-1 : ℂ)^n • v := by
  let a : ℂ := twice j
  let B : Matrix ι ι ℂ := Matrix.of (fun i _ ↦ v i)
  have hYB : ((π * Complex.I : ℂ) • X) * B =
      (π * Complex.I * a) • B := by
    ext i k
    have hi := congrFun hv i
    change (Finset.univ.sum (fun l => X i l * v l)) = a * v i at hi
    change (Finset.univ.sum (fun l =>
      ((π * Complex.I : ℂ) * X i l) * v l)) =
      (π * Complex.I * a) * v i
    calc
      (Finset.univ.sum (fun l =>
          ((π * Complex.I : ℂ) * X i l) * v l))
          = Finset.univ.sum (fun l =>
              (π * Complex.I : ℂ) * (X i l * v l)) := by
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = (π * Complex.I : ℂ) *
          (Finset.univ.sum (fun l => X i l * v l)) := by
            rw [Finset.mul_sum]
      _ = (π * Complex.I : ℂ) * (a * v i) := by rw [hi]
      _ = (π * Complex.I * a) * v i := by ring
  let E : Matrix ι ι ℂ :=
    NormedSpace.exp ((π * Complex.I : ℂ) • X)
  have hExp : E * B = Complex.exp (π * Complex.I * a) • B :=
    regular_eigen_exp hYB
  have ha : a = standardDiagonal (n + 1) j :=
    (matrix_string_diagonal n j).symm
  have hc : Complex.exp (π * Complex.I * a) = (-1 : ℂ) ^ n := by
    calc
      Complex.exp (π * Complex.I * a)
          = Complex.exp (π * Complex.I * standardDiagonal (n + 1) j) := by
            rw [ha]
      _ = Complex.exp (π * Complex.I * ((↑(n + 1) : ℂ) - 1)) :=
        matrix_standard_phase (n := n + 1) j
      _ = (-1 : ℂ) ^ ((n + 1) + 1) := matrix_length_sign (n + 1)
      _ = (-1 : ℂ) ^ n := by
        simp only [pow_succ]
        ring
  change Matrix.toLin' E v = (-1 : ℂ) ^ n • v
  rw [← hc]
  funext i
  change (Finset.univ.sum (fun k => E i k * v k)) =
    Complex.exp (π * Complex.I * a) * v i
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) hExp
  change (Finset.univ.sum (fun k => E i k * v k)) =
    Complex.exp (π * Complex.I * a) * v i at hi
  exact hi

theorem matrix_phase_scalar_action {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (s :
    ℂ) :
    X = Matrix.scalar ι s ↔ ∀ v, Matrix.toLin' X v = s • v := by
  have hscalar : ∀ v : ι → ℂ, Matrix.toLin' (Matrix.scalar ι s) v = s • v := by
    intro v
    funext i
    change (∑ j, Matrix.scalar ι s i j * v j) = (s • v) i
    simp [Matrix.scalar, Matrix.diagonal]
  constructor
  · intro h v
    rw [h]
    exact hscalar v
  · intro h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [h v, hscalar v]

theorem matrix_phase_unit_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (Matrix ι ι ℂ)ˣ) (k :
    ℕ) :
    u = (-1)^k ↔ ∀ v, Matrix.toLin' u.val v = ((-1 : ℂ)^k) • v := by
  have hunitneg : (((-1 : (Matrix ι ι ℂ)ˣ)).val) = (-1 : Matrix ι ι ℂ) := by
    simp
  have hneg : Matrix.scalar ι (-1 : ℂ) = (-1 : Matrix ι ι ℂ) := by
    rw [map_neg, map_one]
  have hval : (((-1 : (Matrix ι ι ℂ)ˣ) ^ k).val) =
      Matrix.scalar ι ((-1 : ℂ) ^ k) := by
    calc
      (((-1 : (Matrix ι ι ℂ)ˣ) ^ k).val) =
          (-1 : Matrix ι ι ℂ) ^ k := by
        simp only [Units.val_pow_eq_pow_val, hunitneg]
      _ = (Matrix.scalar ι (-1 : ℂ)) ^ k :=
        congrArg (fun A : Matrix ι ι ℂ => A ^ k) hneg.symm
      _ = Matrix.scalar ι ((-1 : ℂ) ^ k) :=
        (map_pow (Matrix.scalar ι) (-1 : ℂ) k).symm
  have hscalar (v : ι → ℂ) :
      Matrix.toLin' (Matrix.scalar ι ((-1 : ℂ) ^ k)) v =
        ((-1 : ℂ) ^ k) • v := by
    have hdiag : Matrix.scalar ι ((-1 : ℂ) ^ k) =
        Matrix.diagonal (fun _ : ι => (-1 : ℂ) ^ k) := by
      ext i j
      simp [Matrix.scalar, Matrix.diagonal, eq_comm]
    ext i
    change ((Matrix.scalar ι ((-1 : ℂ) ^ k)).mulVec v) i =
      (((-1 : ℂ) ^ k) • v) i
    rw [hdiag]
    simp [Matrix.mulVec_diagonal]
  constructor
  · intro h v
    rw [h, hval]
    exact hscalar v
  · intro h
    apply Units.ext
    apply (Matrix.toLin').injective
    apply LinearMap.ext
    intro v
    rw [h v, hval]
    exact (hscalar v).symm

theorem matrix_phase_separates {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι →
    ℂ) {s t : ℂ} (hs : Matrix.toLin' X v = s • v) (ht : X = Matrix.scalar ι t) (hv : v ≠ 0) :
    s = t := by
  subst X
  change (Matrix.diagonal (fun _ : ι => t)).mulVec v = s • v at hs
  have hmul : (Matrix.diagonal (fun _ : ι => t)).mulVec v = t • v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    rfl
  exact (smul_left_injective ℂ hv) (hs.symm.trans hmul)

end BMSZ.Counting.Analytic
