import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # The two-index degree estimate and the diagonal creation term -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The remainder bound persists after summation over both matrix indices. -/
theorem double_remainder {ι : Type} {n d : ℕ} (p : Pol ι) (u v : Fin n → Fin n → Pol ι)
    (c : Fin n → Fin n → ℂ)
    (h : ∀ i j, totalDegree (u i j - v i j * p) ≤ d) :
  totalDegree ((∑ i, ∑ j, c i j • u i j) - (∑ i, ∑ j, c i j • v i j) * p) ≤ d := by
  rw [← mem_restrictTotalDegree]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  rw [mem_restrictTotalDegree]
  exact scale_remainder p (u i) (v i) (c i) (h i)

/-- No diagonal letter pair has a quadratic creation part. -/
theorem creation_zero {ι : Type} [Fintype ι] (σ : ι → Bool) (i : ι) :
  quadraticSite σ i i = 0 := by
  classical
  cases h : σ i <;> simp [quadraticSite, h]

end BMSZ.AC.TypeA.HomSymbol
