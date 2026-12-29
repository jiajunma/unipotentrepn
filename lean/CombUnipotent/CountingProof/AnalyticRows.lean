import CombUnipotent.CountingProof.AnalyticOrbit

/-! # The two orbit tests on the rows computed from a nilpotent

Recover the positive rows from the dimension and the endomorphism
alone before applying either criterion.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {X : lie D}

/-- Compute the positive rows using the ranks through the dimension of
the standard representation. The dimension bound removes any need for
a chosen nilpotence exponent. -/
def jordanRows (X : lie D) : DualPart :=
  (diagram (jordanColumns X.val (finrank ℂ V))
    (jordan_sorted X.val (finrank ℂ V))).transpose.colLens

theorem rows_computed (hx : IsNilpotent X.val) : Rows X (jordanRows X) := by
  obtain ⟨xs, h⟩ := rows_exist hx
  obtain ⟨m, hm⟩ := hx
  have hn : X.val ^ finrank ℂ V = 0 := by
    rw [← LinearMap.ker_eq_top]
    apply top_unique
    have := Module.End.ker_pow_le_ker_pow_finrank X.val m
    rwa [hm, LinearMap.ker_zero] at this
  have he : diagram (jordanColumns X.val (finrank ℂ V)) (jordan_sorted _ _) =
      (diagram xs h.sorted).transpose := by
    refine SetLike.ext fun ⟨i,j⟩ ↦ ?_
    have hw := h.columns.height j
    rw [YoungDiagram.colLens_getD] at hw
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen,
      column_diagram, nilpotent_column hn, hw]
  unfold jordanRows
  rw [he, YoungDiagram.transpose_transpose, diagram, YoungDiagram.colLens_ofColLens h.positive]
  exact h

theorem analytic_orbit_iff (hx : IsNilpotent X.val) (hf : f ≠ .cover) :
    AnalyticOrbit X ↔ ∀ d ∈ jordanRows X, d % 2 = goodBit n f :=
  orbit_parity_iff (rows_computed hx) hf

theorem analytic_cover_iff {D : Model n .cover V} {X : lie D} (hx : IsNilpotent X.val) :
    AnalyticOrbit X ↔ ∀ d ∈ jordanRows X, ∀ e ∈ jordanRows X, d % 2 = e % 2 :=
  orbit_cover_parity_iff (rows_computed hx)

end BMSZ.Counting.DualGroup
