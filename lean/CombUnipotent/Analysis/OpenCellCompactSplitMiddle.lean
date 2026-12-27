import CombUnipotent.Analysis.OpenCellCompactSplitFlag

/-! # The middle summand of the infinitesimal parabolic -/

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
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam
variable (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)


def middleForm := (W.smallForm M).compl₁₂ Y.j.toLinearMap Y.j.toLinearMap

def restrictMiddle (Y : Gram.Witt Q A B Z) (X : D →L[ℝ] D) : U →L[ℝ] U :=
  (compression Y).comp (X.comp Y.j.toContinuousLinearMap)

def liftMiddle (Y : Gram.Witt Q A B Z) (X : U →L[ℝ] U) : D →L[ℝ] D :=
  Y.j.toContinuousLinearMap.comp (X.comp (compression Y))

include hj in
omit [FiniteDimensional ℝ Z] in
theorem compressed_reverse (x : D) (u : U) :
    M.form (Y.j u) x = M.form (Y.j u) (Y.j (compression Y x)) := by
  rw [M.swap,M.swap (Y.j u) (Y.j _),W.compressed_form M hj x]

include hj in
omit [FiniteDimensional ℝ Z] in
theorem restrictMiddle_mem {X : D →L[ℝ] D} (hX : X ∈ lie (W.smallForm M) W.b) :
    restrictMiddle Y X ∈ lie (W.middleForm M) W.a := by
  constructor
  · intro x y
    change M.form (Y.j (compression Y (X (Y.j x)))) (Y.j y) +
      M.form (Y.j x) (Y.j (compression Y (X (Y.j y)))) = 0
    rw [← W.compressed_form M hj,← W.compressed_reverse M hj]
    exact hX.1 _ _
  · intro i x
    change compression Y (X (Y.j (W.a i x))) = W.a i (compression Y (X (Y.j x)))
    rw [← W.middle,hX.2,W.compressed_extra M]

include hj in
omit [FiniteDimensional ℝ Z] in
theorem liftMiddle_mem {X : U →L[ℝ] U} (hX : X ∈ lie (W.middleForm M) W.a) :
    liftMiddle Y X ∈ lie (W.smallForm M) W.b := by
  constructor
  · intro x y
    change M.form (Y.j (X (compression Y x))) y +
      M.form x (Y.j (X (compression Y y))) = 0
    rw [W.compressed_reverse M hj,W.compressed_form M hj x]
    exact hX.1 _ _
  · intro i x
    change Y.j (X (compression Y (W.b i x))) = W.b i (Y.j (X (compression Y x)))
    rw [W.compressed_extra M,hX.2,W.middle]

omit [FiniteDimensional ℝ Z] in
theorem liftMiddle_fixed (Y : Gram.Witt Q A B Z) (X : U →L[ℝ] U) (x : U) :
    liftMiddle Y X (Y.j x) = Y.j (X x) := by
  change Y.j (X (adjoint Y.j.toContinuousLinearMap (Y.j x))) = _
  rw [Gram.left_inverse]

omit [FiniteDimensional ℝ Z] in
theorem liftMiddle_zero (Y : Gram.Witt Q A B Z) (X : U →L[ℝ] U) (z : Z) :
    liftMiddle Y X (Y.l z) = 0 := by
  change Y.j (X (adjoint Y.j.toContinuousLinearMap (Y.l z))) = _
  rw [Gram.adjoint_zero Y.j (Y.orth z),map_zero,map_zero]

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
