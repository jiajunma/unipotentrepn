import CombUnipotent.Analysis.OpenCellCompactComponentsTheorem

/-! # Continuity of arbitrary real defining coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
namespace MatrixCoordinates
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {T : S.G →* (D →L[ℝ] D)} (C : MatrixCoordinates S T)

include C in
omit [FiniteDimensional ℝ D] in
theorem cont : Continuous T := by
  let : NormedAddCommGroup S.V := S.space.polarInner.toNormedAddCommGroup
  let : InnerProductSpace ℂ S.V := InnerProductSpace.ofCore S.space.polarInner.toCore
  let : InnerProductSpace ℝ S.V := InnerProductSpace.complexToReal
  let : FiniteDimensional ℝ S.V := FiniteDimensional.trans ℝ ℂ S.V
  let e := C.e.toContinuousLinearEquiv
  have h := S.native.native.proper_realMatrix.continuous.comp S.native.cover.cont
  have he : T = fun g ↦ e.toContinuousLinearMap.comp
      ((S.matrix.realMatrix (S.native.cover.proj g)).comp e.symm.toContinuousLinearMap) := by
    funext g
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := C.e.surjective u
    rw [C.action]
    change _ = C.e (S.matrix.realMatrix _ (C.e.symm (C.e x)))
    rw [C.e.symm_apply_apply]
    rfl
  rw [he]
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

end MatrixCoordinates

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
