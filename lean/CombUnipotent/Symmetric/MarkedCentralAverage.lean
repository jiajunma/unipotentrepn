import CombUnipotent.Symmetric.MarkedSimpleOrbit
import CombUnipotent.Symmetric.MarkedSimpleStable
import CombUnipotent.Symmetric.MarkedKernelVector

/-! # Finite rank for a central subgroup controls the full orbit of an average -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen.Moment
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)

variable [MeasurableSpace K] (dk : Measure K) [PolynormableSpace ℂ X.V]

/-- Every translate of a compact average is the average of a translate.
The finite rank condition is imposed on the kernel, independently of the vector. -/
theorem finite_average_orbit (hz : ∀ g k, Commute g (i k))
    (ha : Admissible dk i (operators X))
    {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) {x y : X.V}
    (hy : ∀ L : X.V →L[ℂ] ℂ, L y = ∫ k, κ k * L (X.act (i k)⁻¹ x) ∂dk) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g ↦ X.act g y)) := by
  obtain ⟨S, hS, hs⟩ := ha κ hk hf
  refine finite_actionSpan_of_le X y S fun g ↦ ?_
  obtain ⟨z, hzS, he⟩ := hs (X.act g x)
  have := separating (X := X.V)
  have heq : X.act g y = z := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [he]
    have h := hy (L.comp (operators X g))
    change L (X.act g y) = ∫ k, κ k * L (X.act g (X.act (i k)⁻¹ x)) ∂dk at h
    simp_rw [fun k ↦ act_inv_commute X (hz g k) x] at h
    exact h
  exact heq.symm ▸ hzS

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [BorelSpace K]
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem exists_finite_actionSpan (hz : ∀ g k, Commute g (i k))
    (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x) (ha : Admissible dk i (operators X))
    {x : X.V} (hx : x ≠ 0) :
    ∃ y : X.V, y ≠ 0 ∧ FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun g ↦ X.act g y)) := by
  obtain ⟨κ, hk, hf, L, hL⟩ := detected_coefficient i X dk hc hx
  obtain ⟨S, _, hs⟩ := ha κ hk hf
  obtain ⟨y, _, hy⟩ := hs x
  refine ⟨y, ?_, finite_average_orbit i X dk hz ha hk hf (x := x) hy⟩
  intro he
  exact hL ((hy L).symm.trans (by rw [he, map_zero]))

/-- Only topological simplicity is required. The nonzero invariant span
is finite dimensional and therefore closed in the Hausdorff topology. -/
theorem finite_of_admissible (hz : ∀ g k, Commute g (i k))
    (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)
    (ha : Admissible dk i (operators X)) (hs : X.Simple) : FiniteDimensional ℂ X.V := by
  have := hs.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
  obtain ⟨y, hy, hf⟩ := exists_finite_actionSpan i X dk hz hc ha hx
  exact finite_of_simple_stable X hs _ (actionSpan_stable X y) y (mem_actionSpan X y) hy

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
