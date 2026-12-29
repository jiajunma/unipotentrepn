import CombUnipotent.Theory.JAMSMatrixFlow
import CombUnipotent.Theory.JAMSQuadraticAction
import CombUnipotent.Theory.JAMSTwoUnits
import CombUnipotent.Theory.JAMSTwoUnitsIdentities
import CombUnipotent.Theory.JAMSTwoUnitsProofs

/-! # The singular Casimir in the split basis of the rank two Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Quadratic

abbrev RealTwoMat := Matrix (Fin 2) (Fin 2) ℝ

def splitH : RealTwoMat := !![1, 0; 0, -1]

def splitK : RealTwoMat := !![0, 1; -1, 0]

def splitE : RealTwoMat := !![0, 1; 0, 0]

def splitF : RealTwoMat := !![0, 0; 1, 0]

theorem singular_value : scalar 2 (linearValues [1, 1]) = -1 / 2 := by
  have hn := NeutralSquare.norm_cube [1, 1]
  norm_num at hn
  have hz : NeutralSquare.norm [1, 1] = 0 := by omega
  rw [scalar, linear_values_square (xs := [1, 1]) (n := 2) (by decide), hz]
  norm_num [Fin.sum_univ_two, Family.twiceRho]

variable {G : Type} [Group G] (X : Action G) (d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V)

/-- The four real tangent matrices act through the complex enveloping algebra. -/
def rootAction (Y : RealTwoMat) : Module.End ℂ X.V :=
  matrixAction X d (Y.map Complex.ofReal)

theorem root_add (Y Z : RealTwoMat) :
    rootAction X d (Y + Z) = rootAction X d Y + rootAction X d Z := by
  unfold rootAction
  rw [← map_add]
  congr 1
  ext i j
  simp

theorem root_sub (Y Z : RealTwoMat) :
    rootAction X d (Y - Z) = rootAction X d Y - rootAction X d Z := by
  unfold rootAction
  rw [← map_sub]
  congr 1
  ext i j
  simp

theorem root_scale (x : ℝ) (Y : RealTwoMat) :
    rootAction X d (x • Y) = (x : ℂ) • rootAction X d Y := by
  unfold rootAction
  rw [← map_smul]
  congr 1
  ext i j
  simp [smul_eq_mul]

theorem root_single (i j : Fin 2) :
    rootAction X d (Matrix.single i j 1) = d (generator i j) := by
  change matrixAction X d _ = matrixAction X d (Matrix.single i j 1)
  congr 1
  ext a b
  simp [Matrix.single_apply, apply_ite]

/-- The trace is zero and the trace Casimir acts by minus one half.
These two facts give the scalar in the second order equation. -/
theorem singular_roots (hd : Family.Killed (linearValues [1, 1]) d) :
    let H := rootAction X d splitH
    let K := rootAction X d splitK
    let E := rootAction X d splitE
    let F := rootAction X d splitF
    (∀ v, K v = E v - F v) ∧
    (∀ v, K (E v) - E (K v) = H v) ∧
    ∀ v, H (H v) + (2 : ℂ) • H v + (4 : ℂ) • F (E v) = -v := by
  have hs : ([1, 1] : List ℕ).sum = 2 := by decide
  have hz := Highest.diagonal_zero hs hd
  rw [Fin.sum_univ_two] at hz
  let A := d (generator 0 0)
  let B := d (generator 1 1)
  let E := d (generator 0 1)
  let F := d (generator 1 0)
  have he (v : X.V) : E (F v) - F (E v) = (A - B) v := by
    have hr : E * F - F * E = A - B := by
      simpa only [if_true] using Highest.generator_relations d 0 1 1 0
    exact DFunLike.congr_fun hr v
  simp only [splitH, splitK, splitE, splitF, split_diagonal_units, rotation_units,
    upper_single, lower_single, root_sub, root_single]
  refine ⟨fun _ ↦ rfl, fun v ↦ (rotation_bracket E F v).trans (he v), ?_⟩
  intro v
  have h := Highest.casimir_action hs hd v
  simp only [Fin.sum_univ_two, singular_value] at h
  change (A - B) ((A - B) v) + (2 : ℂ) • (A - B) v + (4 : ℂ) • F (E v) = -v
  rw [diagonal_square A B hz, ← he]
  exact casimir_vector _ _ _ _ _ h

end BMSZ.Theory.Paper.JAMS.RankTwo
