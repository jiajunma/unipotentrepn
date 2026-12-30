import CombUnipotent.AC.HomPoints

/-! # Degree bounds under contraction and linear combination -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- A scalar correction preserves the bound on a homogeneous polynomial. -/
theorem half_degree {ι : Type} {d : ℕ} (p : Slot ι d) (c : ℂ) :
  totalDegree (c • p.val) ≤ d := by
  have hp : totalDegree p.val ≤ d :=
    Fock.degree_le ((mem_homogeneousSubmodule d _).mp p.property)
  exact (mem_restrictTotalDegree _ _ _).mp
    (Submodule.smul_mem (restrictTotalDegree ι ℂ d) c
      ((mem_restrictTotalDegree _ _ _).mpr hp))

/-- Contracting the paired index adds only terms of bounded degree. -/
theorem sum_remainder {ι κ : Type} [Fintype κ] {d : ℕ} (p : Pol ι) (u v : κ → Pol ι)
    (h : ∀ a, totalDegree (u a - v a * p) ≤ d) (w : Pol ι) (hw : totalDegree w ≤ d) :
  totalDegree (((∑ a, u a) + w) - (∑ a, v a) * p) ≤ d := by
  rw [Finset.sum_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hsum : (∑ a, (u a - v a * p)) ∈ restrictTotalDegree ι ℂ d :=
    Submodule.sum_mem _ (fun a _ => (mem_restrictTotalDegree _ _ _).mpr (h a))
  have hw' : w ∈ restrictTotalDegree ι ℂ d :=
    (mem_restrictTotalDegree _ _ _).mpr hw
  exact (mem_restrictTotalDegree _ _ _).mp
    ((restrictTotalDegree ι ℂ d).add_mem hsum hw')

/-- Finite linear combinations preserve the principal symbol calculation. -/
theorem scale_remainder {ι κ : Type} [Fintype κ] {d : ℕ} (p : Pol ι) (u v : κ → Pol ι) (c : κ → ℂ)
    (h : ∀ a, totalDegree (u a - v a * p) ≤ d) :
  totalDegree ((∑ a, c a • u a) - (∑ a, c a • v a) * p) ≤ d := by
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [← mem_restrictTotalDegree]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  rw [mem_restrictTotalDegree]
  exact h a

end BMSZ.AC.TypeA.HomSymbol
