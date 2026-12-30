import CombUnipotent.Howe.WeylAlternant
import CombUnipotent.Howe.WeylLinearRoots
import CombUnipotent.Theory.JAMSLinearIndependence

/-! # The diagonal trace comparison in the actual doubled list coordinates -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.Family Module
open Counting.Continuation.AV.Flag.Roots
open scoped Classical
set_option maxHeartbeats 1100000

variable {f : Family} {n : ℕ} {l : List ℤ}

/-- Type A keeps all coordinates, including their common central shift. -/
def linearFunctional (n : ℕ) (l : List ℤ) : (matrixFlag .linear n).Weight :=
  ∑ i : Fin n, ((l.getD i.val 0 : ℂ) / 2) • cartanCoordinate .linear i

theorem linear_relations (hl : l.length = n) :
    (matrixRoots .linear n).relations (linearFunctional n l) = Family.linear.verma n l := by
  apply matrix_verma
  intro H
  change linearFunctional n l H - (matrixRoots .linear n).rho H = _
  rw [linear_matrix_rho H,linear_weight_sum hl]
  congr 1
  let d : (matrixFlag .linear n).h := H
  change (∑ i : Fin n, ((l.getD i.val 0 : ℂ) / 2) • cartanCoordinate .linear i) d = _
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ rfl)

theorem linear_list_character (hl : l.length = n) :
    (matrixRoots .linear n).canonical.χ (linearFunctional n l) = linearChar n l := by
  apply (linear_character_iff hl _).mp
  rw [← linear_relations hl]
  exact (matrixRoots .linear n).canonical.on_verma _

theorem classical_list_character (f : Family) (n : ℕ) (l : List ℤ) :
    (matrixRoots f n).canonical.χ (neutralFunctional f n l) = classicalChar f n l :=
  ((matrixRoots f n).canonical_eq _ (matrixRoots f n).centre_theorem.system).symm

/-- A single statement retaining vanishing on every element of the specified
ideal, trace normalization and all coefficients of the diagonal identity. -/
def listFormula (f : Family) (n : ℕ) (η : (matrixFlag f n).Weight)
    (χ : TypeAPacket.Character (f.U n)) (J : TwoSidedIdeal (f.U n)) : Prop :=
  letI := weylEnumeration f n
  let T := matrixRoots f n
  (∀ u ∈ J, normalized χ u = 0) ∧ normalized χ 1 = 1 ∧
    ∀ (H : (matrixFlag f n).h) (d : ℕ),
    let p := T.lineMoment η T.rho H d
    let m := T.wallOrder η
    (T.residualProduct η).eval 0 ≠ 0 ∧
    (∀ j < m, p.coeff j = 0) ∧
    (∑ k ∈ Finset.range (d+1), (d.choose k : ℂ) * T.altMoment T.rho H (d-k) *
      normalized χ ((matrixData f n).gen H.val ^ k)) =
      p.coeff m * T.corootProduct T.rho / (T.residualProduct η).eval 0

theorem list_formula_of_character (η : (matrixFlag f n).Weight)
    (χ : TypeAPacket.Character (f.U n)) (J : TwoSidedIdeal (f.U n))
    (hχ : (matrixRoots f n).canonical.χ η = χ) (hJ : ∀ u ∈ J, normalized χ u = 0) :
    listFormula f n η χ J := by
  refine ⟨hJ,trace_one χ,fun H d ↦ ?_⟩
  subst χ
  exact diagonal_alternant η H d

theorem linear_list_trace (hl : l.length = n) (J : TwoSidedIdeal (Family.linear.U n))
    (hJ : Over l J) : listFormula .linear n (linearFunctional n l) (linearChar n l) J :=
  list_formula_of_character _ _ J (linear_list_character hl) (linear_trace_vanishes hl J hJ)

theorem classical_list_trace (hc : classicalSize f n) (hl : l.length = n / 2)
    (J : TwoSidedIdeal (f.U n)) (hJ : Over l J) :
    listFormula f n (neutralFunctional f n l) (classicalChar f n l) J :=
  list_formula_of_character _ _ J (classical_list_character f n l)
    (classical_trace_vanishes hc hl J hJ)

end BMSZ.Theory.CentralTrace
