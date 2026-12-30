import CombUnipotent.AC.HomPoints

/-! # Degree control after subtraction of the signed creation term -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000

/-- The creation term has degree two, including the zero cases. -/
theorem site_degree {ι : Type} [Fintype ι] (σ : ι → Bool) (i j : ι) :
  IsHomogeneous (quadraticSite σ i j) 2 := by
  have hz : IsHomogeneous (0 : Pol ι) 1 :=
    (mem_homogeneousSubmodule 1 _).mp (Submodule.zero_mem _)
  unfold quadraticSite
  have he : IsHomogeneous (if σ i then X i else 0 : Pol ι) 1 := by
    split
    · exact isHomogeneous_X ℂ i
    · exact hz
  have hf : IsHomogeneous (if σ j then 0 else X j : Pol ι) 1 := by
    split
    · exact hz
    · exact isHomogeneous_X ℂ j
  exact he.mul hf

/-- The target symbol is quadratic on every rectangle. -/
theorem target_quadratic {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (i j : Fin N) :
  IsHomogeneous (targetEntry s t i j) 2 := by
  apply (mem_homogeneousSubmodule 2 _).mp
  unfold targetEntry
  apply Submodule.sum_mem
  intro a _
  exact (mem_homogeneousSubmodule 2 _).mpr (site_degree _ _ _)

/-- Removing the raising term leaves degree at most the input degree. -/
theorem site_tail {ι : Type} [Fintype ι] (σ : ι → Bool) (i j : ι)
    {d : ℕ} (p : Slot ι d) :
  totalDegree
      ((if σ i then X i * (if σ j then pderiv j p.val else X j * p.val)
             else -pderiv i (if σ j then pderiv j p.val else X j * p.val))
        - quadraticSite σ i j * p.val) ≤ d := by
  have hp := (mem_homogeneousSubmodule d _).mp p.property
  cases hi : σ i <;> cases hj : σ j
  · simp only [quadraticSite, hi, hj, Bool.false_eq_true, ite_false, zero_mul,
      sub_zero, totalDegree_neg]
    exact (Fock.degree_le (((isHomogeneous_X ℂ j).mul hp).pderiv (i := i))).trans (by omega)
  · simp only [quadraticSite, hi, hj, Bool.false_eq_true, ite_false, ite_true,
      zero_mul, sub_zero, totalDegree_neg]
    exact (Fock.degree_le ((hp.pderiv (i := j)).pderiv (i := i))).trans (by omega)
  · simp [quadraticSite, hi, hj, mul_assoc]
  · simp only [quadraticSite, hi, hj, ite_true, mul_zero, zero_mul, sub_zero]
    exact Tail.mixed_degree i j hp

end BMSZ.AC.TypeA.HomSymbol
