import CombUnipotent.Analysis.OpenCellCompactTenMatrix

/-! # The two matrix types in the open-orbit theorem from the defining diagram -/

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
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

namespace Diagram

variable (d : Diagram S A U R l m n) (p : d.Phases)

theorem symplectic (h : A.sig.kind = .C ∨ A.sig.kind = .M) :
    A.space.ε = -1 ∧ A.space.d = -1 := by
  rw [A.native.matched.eps,A.native.matched.d]
  rcases h with h|h <;> simp [Polar.Lie.sign,Polar.Lie.diagonal,Polar.Lie.grading,h]

include d p C C₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem defining : DefiningType.{0} A₀ T := by
  by_cases ht : R.sig.kind = .M
  · obtain ⟨z,hz⟩ := C₀.small p.large
    obtain ⟨hε,hd⟩ := symplectic (Or.inr (d.mp.mp ht))
    exact .metaplectic z hz A.space hε hd C.e A.native.defining.data.rep A.onto C.action
  · exact .faithful (C₀.faithful p.large ht)

include d p C₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem linear (hs : S.sig.kind ≠ .B) : Function.Injective T := by
  apply C₀.faithful p.large
  rw [ne_eq,d.mp,d.src]
  cases he : S.sig.kind <;> simp [Kind.dual,he] at hs ⊢

end Diagram

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
