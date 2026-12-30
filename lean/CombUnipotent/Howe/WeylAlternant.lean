import CombUnipotent.Howe.WeylResidue
import CombUnipotent.Howe.CentralVerma

/-! # Normalized central trace on the actual matrix flags, at all weights -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.Family
open Counting.Continuation.AV.Flag.Roots
open scoped Classical
set_option maxHeartbeats 900000

variable {f : Family} {n : ℕ}

section
variable [Fintype (matrixRoots f n).weyl]

/-- The regular formula has the dimension factor in the denominator. -/
theorem regular_alternant (η : (matrixFlag f n).Weight) (hr : (matrixRoots f n).RegularWeight η)
    (H : (matrixFlag f n).h) (d : ℕ) :
    let T := matrixRoots f n
    T.convolution H d (centralMoment η H) =
      T.altMoment η H d * T.corootProduct T.rho / T.corootProduct η :=
  (eq_div_iff ((matrixRoots f n).corootProduct_ne η hr)).mpr (all_cross η H d).symm

theorem alternant_limit (η : (matrixFlag f n).Weight) (H : (matrixFlag f n).h) (d : ℕ) :
    let T := matrixRoots f n
    let p := T.lineMoment η T.rho H d
    let m := T.wallOrder η
    (T.residualProduct η).eval 0 ≠ 0 ∧
    (∀ j < m, p.coeff j = 0) ∧
    T.convolution H d (centralMoment η H) =
      p.coeff m * T.corootProduct T.rho / (T.residualProduct η).eval 0 := by
  let T := matrixRoots f n
  obtain ⟨q,hq⟩ := convolution_lines H d η T.rho
  have h0 := hq 0
  rw [zero_smul,add_zero] at h0
  have h := coefficient_quotient (p := T.lineMoment η T.rho H d) (q := q) (m := T.wallOrder η)
    (T.corootProduct_ne T.rho T.rho_regular) (T.residual_nonzero η) (by
      intro t
      rw [T.lineMoment_eval,hq,← T.factor_product]
      exact all_cross _ H d)
  rw [h0] at h
  exact ⟨T.residual_nonzero η,h⟩

end

/-- A finite enumeration for the actual matrix Weyl group. -/
def weylEnumeration (f : Family) (n : ℕ) : Fintype (matrixRoots f n).weyl :=
  @Fintype.ofFinite _ (matrixRoots f n).finite_weyl

/-- Z3, coefficient by coefficient with the common factorial removed.
This includes rootless flags and singular weights, with no test module as input. -/
theorem diagonal_alternant (η : (matrixFlag f n).Weight) (H : (matrixFlag f n).h) (d : ℕ) :
    letI := weylEnumeration f n
    let T := matrixRoots f n
    let p := T.lineMoment η T.rho H d
    let m := T.wallOrder η
    (T.residualProduct η).eval 0 ≠ 0 ∧
    (∀ j < m, p.coeff j = 0) ∧
    (∑ k ∈ Finset.range (d+1), (d.choose k : ℂ) * T.altMoment T.rho H (d-k) *
      normalized (T.canonical.χ η) ((matrixData f n).gen H.val ^ k)) =
      p.coeff m * T.corootProduct T.rho / (T.residualProduct η).eval 0 := by
  letI := weylEnumeration f n
  exact alternant_limit η H d

end BMSZ.Theory.CentralTrace
