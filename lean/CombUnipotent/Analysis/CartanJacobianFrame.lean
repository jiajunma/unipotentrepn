import CombUnipotent.Analysis.CartanJacobianChart

/-!
# The Jacobian of the Cartan differential

In opposite root coordinates the two compact directions have columns
(exp α / 2, exp (-α) / 2) and (1, 1). The factor 1/2 fixes a basis of
the first angular tangent space. The remaining compact centralizer and
radial directions give identity blocks.
-/

noncomputable section

namespace BMSZ.Analysis.Polar

open Real RootDensity Matrix

variable (R : Signature) (m : ℕ)

/-- The last compact directions are those of the centralizer. -/
abbrev Angles := (R.Positive ⊕ R.Positive) ⊕ Fin m
abbrev Axes := Angles R m ⊕ Fin R.rank

scoped instance posDec : DecidableEq R.Positive := Classical.typeDecidableEq _

private theorem det_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (fromBlocks (diagonal (fun i ↦ exp (v i) / 2)) (1 : Matrix ι ι ℝ)
      (diagonal (fun i ↦ exp (-v i) / 2)) (1 : Matrix ι ι ℝ)).det =
    ∏ i, sinh (v i) := by
  let : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  rw [det_fromBlocks₂₂,det_one, invOf_one, one_mul, one_mul, one_mul,diagonal_sub,det_diagonal]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sinh_eq,sub_div]

def weights (t : Coord R.rank) : Matrix (R.Positive ⊕ R.Positive)
    (R.Positive ⊕ R.Positive) ℝ :=
  fromBlocks
    (diagonal (fun a ↦ exp (R.rootVal t a) / 2)) 1
    (diagonal (fun a ↦ exp (-R.rootVal t a) / 2)) 1

theorem det_weights (t : Coord R.rank) : (weights R t).det = R.rootProd sinh t := by
  exact (det_exp (R.rootVal t)).trans (R.prod_rootVal sinh t)

def block (t : Coord R.rank) : Matrix (Axes R m) (Axes R m) ℝ :=
  fromBlocks (fromBlocks (weights R t) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 1

theorem det_block (t : Coord R.rank) : (block R m t).det = R.rootProd sinh t := by
  rw [block, det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂,det_one,det_one,mul_one,mul_one,
    det_weights]

/-- Left logarithmic derivative, written in opposite root bases. The final
volume preserving change of basis is allowed to depend on the full parameter. -/
def frame (t : Coord R.rank) (A : Matrix (Angles R m) (Angles R m) ℝ)
    (Q : Matrix (Axes R m) (Axes R m) ℝ) :=
  Q * block R m t * fromBlocks A 0 0 1

theorem det_frame_of_abs (t : Coord R.rank) (A : Matrix (Angles R m) (Angles R m) ℝ)
    {Q : Matrix (Axes R m) (Axes R m) ℝ} (h1 : |Q.det| = 1) :
    |(frame R m t A Q).det| = |A.det| * |R.rootProd sinh t| := by
  rw [frame,det_mul,det_mul,det_block,det_fromBlocks_zero₁₂,det_one,mul_one,
    abs_mul,abs_mul,h1,one_mul,mul_comm]

theorem det_frame (t : Coord R.rank) (A : Matrix (Angles R m) (Angles R m) ℝ)
    {Q : Matrix (Axes R m) (Axes R m) ℝ} (hQ : Qᵀ * Q = 1) :
    |(frame R m t A Q).det| = |A.det| * |R.rootProd sinh t| := by
  have h := congrArg Matrix.det hQ
  rw [det_mul,det_transpose,det_one] at h
  have h1 : |Q.det| = 1 := by
    nlinarith [sq_abs Q.det,abs_nonneg Q.det]
  exact det_frame_of_abs R m t A h1

variable {G X : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X]

/-- First order data for a KAK chart. The transition rule expresses
left invariance of the logarithmic derivative before taking determinants. -/
structure Differential (P : Chart G (X × Coord R.rank)) where
  b : Module.Basis (Axes R m) ℝ (X × Coord R.rank)
  A : X → Matrix (Angles R m) (Angles R m) ℝ
  Q : (X × Coord R.rank) → Matrix (Axes R m) (Axes R m) ℝ
  unitDet : ∀ x ∈ P.D, |(Q x).det| = 1
  compat : ∀ g x, x ∈ overlap P.F P.D g →
    let y := change P.F P.B g x
    frame R m y.2 (A y.1) (Q y) * LinearMap.toMatrix b b (P.deriv g x).toLinearMap =
      frame R m x.2 (A x.1) (Q x)

namespace Differential

variable {R m} {P : Chart G (X × Coord R.rank)} (H : Differential R m P)

def weight (x : X × Coord R.rank) := |(H.A x.1).det| * |R.rootProd sinh x.2|

theorem transition (g : G) (x : X × Coord R.rank) (hx : x ∈ overlap P.F P.D g) :
    |(P.deriv g x).det| * H.weight (change P.F P.B g x) = H.weight x := by
  have h := congrArg (fun M ↦ |Matrix.det M|) (H.compat g x hx)
  rw [det_mul, abs_mul, det_frame_of_abs R m _ _ (H.unitDet _ (P.transport hx).1.1),
    det_frame_of_abs R m _ _ (H.unitDet _ hx.1), LinearMap.det_toMatrix, mul_comm] at h
  exact h

end Differential
end BMSZ.Analysis.Polar
