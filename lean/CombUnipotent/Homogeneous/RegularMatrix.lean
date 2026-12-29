import CombUnipotent.Homogeneous.RegularFamily

/-! # Coordinate tests for regular families and inverses of polynomial matrices -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap
open scoped Classical

variable {K X Y : Type*} [Field K] {A : CoordAlg K X} {B : CoordAlg K Y} {x : X}
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem RegFamily.matrix_iff {M : X → Matrix κ ι K} :
    RegFamily A (fun t ↦ Matrix.toLin' (M t)) x ↔
      ∀ i j, RegAt A (fun t ↦ M t i j) x := by
  constructor
  · intro h i j
    have hh := h (Pi.single j 1) (LinearMap.proj i)
    change RegAt A (fun t ↦ (M t).mulVec (Pi.single j 1) i) x at hh
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hh
  intro h v l
  have he : (fun t ↦ l (Matrix.toLin' (M t) v)) =
      (fun t ↦ ∑ i, (∑ j, M t i j * v j) * l (Pi.basisFun K κ i)) := by
    funext t
    have hh := congrArg l ((Pi.basisFun K κ).sum_repr (Matrix.toLin' (M t) v))
    simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at hh
    exact hh.symm
  rw [he]
  refine RegAt.sum Finset.univ (fun i t ↦ (∑ j, M t i j * v j) * l (Pi.basisFun K κ i))
    (fun i _ ↦ RegAt.mul ?_ (RegAt.constant _ _ _))
  exact RegAt.sum Finset.univ (fun j t ↦ M t i j * v j)
    (fun j _ ↦ (h i j).mul (RegAt.constant _ _ _))

theorem evaluated_regular (M : Matrix κ ι A) (x : X) :
    RegFamily A (fun t ↦ Matrix.toLin' (M.map (evalAt A t))) x :=
  RegFamily.matrix_iff.mpr (fun i j ↦ RegAt.polynomial (M i j).property x)

theorem inverse_regular (M : Matrix ι ι A) (hx : M.det.val x ≠ 0) :
    RegFamily A (fun t ↦ Matrix.toLin' ((M.map (evalAt A t))⁻¹)) x := by
  apply RegFamily.matrix_iff.mpr
  intro i j
  have he : (fun t ↦ (M.map (evalAt A t))⁻¹ i j) =
      (fun t ↦ (M.det.val t)⁻¹ * (M.adjugate i j).val t) := by
    funext t
    change (((evalAt A t).mapMatrix M)⁻¹) i j =
      (evalAt A t M.det)⁻¹ * ((evalAt A t).mapMatrix M.adjugate) i j
    rw [Matrix.inv_def,Ring.inverse_eq_inv,AlgHom.map_det,AlgHom.map_adjugate]
    rfl
  rw [he]
  exact ((RegAt.polynomial M.det.property x).inv hx).mul
    (RegAt.polynomial (M.adjugate i j).property x)

end BMSZ.Homogeneous
