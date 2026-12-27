import CombUnipotent.Analysis.OpenCellCompactCharacterBounds

/-! # Restriction to the diagonal subgroup, formula (7.13) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
variable {K : Type*} [Group K] {i : K →* J}
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

def diagonalLift : G →* P where
  toFun g := ⟨a g * b (m g),R.diagonal g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change a (x*y) * b (m (x*y)) = a x * b (m x) * (a y * b (m y))
    rw [map_mul,map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (a y),
      (R.commute y (m x)).eq,mul_assoc])

theorem diagonal_det (g : G) :
    |(planeEnd Y T (diagonalLift R g)).det| = 1 := by
  have he := (double_of_modulus R (δ := fun t ↦ Real.nnabs (planeEnd Y T t).det)
    (s := 1) (fun t _ ↦ by rw [Real.coe_nnabs,Real.rpow_one])).unit g
  have hz := congrArg (fun x : ℝ≥0 ↦ (x:ℝ)) he
  rw [Real.coe_nnabs,NNReal.coe_one] at hz
  exact hz

theorem induce_diagonal (g : G) :
    W.induce M hj R ψ (diagonalLift R g) = ψ (diagonalLift R g) := by
  change (↑(|(planeEnd Y T (diagonalLift R g)).det| ^
      ((W.planeDatum M hj).exponent / 2)) : ℂ) * _ = _
  rw [diagonal_det,Real.one_rpow,Complex.ofReal_one,one_mul]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem diagonal_continuous [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace J] [IsTopologicalGroup J]
    (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Continuous (diagonalLift R) :=
  (ha.mul (hb.comp hm)).subtype_mk _

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
