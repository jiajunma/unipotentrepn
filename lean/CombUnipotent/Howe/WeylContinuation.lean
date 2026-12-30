import CombUnipotent.Howe.WeylDimension
import CombUnipotent.Howe.WeylDenseTests
import CombUnipotent.Annihilator.CharacterPolynomial

/-! # The multiplied alternating trace identity at every complex parameter -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical
set_option maxHeartbeats 900000

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

open Polynomial

theorem product_lines : onWeightLines R.corootProduct := by
  intro x y
  refine ⟨∏ a : R.positive, (C (x (R.coroot a.val)) + X * C (y (R.coroot a.val))), fun t ↦ ?_⟩
  simp only [eval_prod,eval_add,eval_mul,eval_C,eval_X,corootProduct,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

variable [Fintype R.weyl]

/-- Numerator in the deformation variable for a fixed Cartan moment. -/
def lineMoment (x y : B.Weight) (H : B.h) (d : ℕ) : ℂ[X] :=
  ∑ w : R.weyl, C (R.wsign w) * (C (w.val x H) + X * C (w.val y H)) ^ d

theorem lineMoment_eval (x y : B.Weight) (H : B.h) (d : ℕ) (t : ℂ) :
    (R.lineMoment x y H d).eval t = R.altMoment (x + t • y) H d := by
  simp only [lineMoment,eval_finsetSum,eval_mul,eval_pow,eval_add,eval_X,eval_C,
    altMoment,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
variable {f : Family} {n : ℕ} [Fintype (matrixRoots f n).weyl]

omit [Fintype (matrixRoots f n).weyl] in
theorem central_lines (H : (matrixFlag f n).h) (d : ℕ) :
    onWeightLines (fun x ↦ centralMoment x H d) := by
  intro x y
  exact (matrixRoots f n).character_polynomial x y (matrixRoots f n).canonical
    (CentralTrace.projection f n ((matrixData f n).gen H.val ^ d))

theorem convolution_lines (H : (matrixFlag f n).h) (d : ℕ) :
    onWeightLines (fun x ↦ (matrixRoots f n).convolution H d (centralMoment x H)) := by
  intro x y
  choose p hp using fun k ↦ central_lines H k x y
  let T := matrixRoots f n
  refine ⟨∑ k ∈ Finset.range (d+1),
    C ((d.choose k : ℂ) * T.altMoment T.rho H (d-k)) * p k,fun t ↦ ?_⟩
  simp only [eval_finsetSum,eval_mul,eval_C,hp,convolution,T]

/-- Clear the product first. There is no regularity restriction in this identity. -/
theorem all_cross (η : (matrixFlag f n).Weight) (H : (matrixFlag f n).h) (d : ℕ) :
    let T := matrixRoots f n
    T.altMoment η H d * T.corootProduct T.rho =
      T.convolution H d (centralMoment η H) * T.corootProduct η := by
  let T := matrixRoots f n
  apply sub_eq_zero.mp
  refine T.dominant_interpolation (fun x ↦ T.altMoment x H d * T.corootProduct T.rho -
    T.convolution H d (centralMoment x H) * T.corootProduct x) ?_ ?_ η
  · intro x y
    obtain ⟨p,hp⟩ := convolution_lines H d x y
    obtain ⟨q,hq⟩ := T.product_lines x y
    exact ⟨T.lineMoment x y H d * C (T.corootProduct T.rho) - p*q,
      fun t ↦ by rw [eval_sub,eval_mul,eval_C,T.lineMoment_eval,eval_mul,hp,hq]⟩
  intro δ hi hd
  exact sub_eq_zero.mpr (finite_cross hi hd H d)

end Flag.Roots

end BMSZ.Counting.Continuation.AV
