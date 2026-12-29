import CombUnipotent.Symmetric.MarkedLineScalars
import CombUnipotent.Symmetric.MarkedLinePaths
import CombUnipotent.Theory.InducedUnitaryHilbert

/-! # Weak differentiation on the full space of a character line -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  (P : Moment.Paths V G I) (hp : OneParameterPaths P) (χ : G →* ℂ) (hc : Continuous χ)

include hp hc in
theorem lineRate_hasDerivAt (j : I) :
    HasDerivAt (fun t : ℝ ↦ χ (P.line j t)) (lineRate P χ j) 0 :=
  deriv_of_subgroup χ hc _ (hp j).1 (hp j).2.1 (hp j).2.2

/-- This is a weak derivative for all continuous linear functionals,
with no choice of coordinates in the dual of the line. -/
def lineDifferential (hp : OneParameterPaths P) (hc : Continuous χ) :
    Moment.Differential P (operators (lineAction χ)) where
  atLine j := lineRate P χ j • (LinearMap.id : End ℂ ℂ)
  deriv j x L := weak_scalar_mul (lineRate_hasDerivAt P hp χ hc j) x L

omit [TopologicalSpace G] in
theorem lineDifferential_unique (D D' : Moment.Differential P (operators (lineAction χ))) :
    D = D' := by
  have h : D.atLine = D'.atLine := by
    funext j
    exact unique_weak_scalar (f := fun t ↦ χ (P.line j t)) _ _ (D.deriv j) (D'.deriv j)
  cases D
  cases D'
  simp only at h
  cases h
  rfl

include hp hc in
theorem lineDifferential_act [Fintype I] (a : Moment.Coordinate V) (x : ℂ) :
    (lineDifferential P χ hp hc).act a x =
      (∑ j, P.coeff a j * lineRate P χ j) * x :=
  scalar_sum_apply (P.coeff a) (lineRate P χ) x

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
