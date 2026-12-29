import CombUnipotent.Analysis.OpenCellInduction
import CombUnipotent.Analysis.OpenCellGeometryOpen
import CombUnipotent.Analysis.IntegralGradedAverages
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Compact averaging on two Fréchet representations

Use the same scalar kernel in both coordinates. A closed linear relation
containing all simultaneous translates contains the pair of averages.
The argument also works for rapidly decreasing kernels on a noncompact group.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open MeasureTheory

section Relation

variable {K E F : Type*} [MeasurableSpace K] {μ : Measure K}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {f : K → E} {g : K → F} {x : E} {y : F}

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
theorem represents_pair (a : Represents μ f x) (b : Represents μ g y) :
    Represents μ (fun k ↦ (f k, g k)) (x, y) := by
  intro L
  let A := L.comp (ContinuousLinearMap.inl ℂ E F)
  let B := L.comp (ContinuousLinearMap.inr ℂ E F)
  have he (u v) : L (u, v) = A u + B v := by
    change L (u, v) = L (u, 0) + L (0, v)
    rw [← map_add]
    simp
  simp only [he]
  exact ⟨(a A).1.add (b B).1, by rw [integral_add (a A).1 (b B).1, (a A).2, (b B).2]⟩

variable [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]

theorem represents_mem (a : Represents μ f x) {N : Submodule ℂ E}
    (hc : IsClosed (N : Set E)) (h : ∀ k, f k ∈ N) : x ∈ N := by
  have := SectionTen.Moment.separating_quotient hc
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  have hz (k) : (L.comp N.mkQL) (f k) = 0 :=
    (congrArg L ((Submodule.Quotient.mk_eq_zero N).mpr (h k))).trans (map_zero L)
  exact ((a (L.comp N.mkQL)).2).trans (by simp only [hz, integral_zero])

theorem average_pair_mem {κ : K → ℂ}
    (a : Represents μ (fun k ↦ κ k • f k) x) (b : Represents μ (fun k ↦ κ k • g k) y)
    {N : Submodule ℂ (E × F)} (hc : IsClosed (N : Set (E × F)))
    (h : ∀ k, (f k, g k) ∈ N) : (x, y) ∈ N :=
  represents_mem (represents_pair a b) hc fun k ↦ N.smul_mem (κ k) (h k)

end Relation

section Compact

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]

/-- No uniform estimate is needed as an input on a compact set. -/
theorem compact_control {T : K → E →L[ℂ] E} (h : ∀ x, Continuous fun k ↦ T k x) :
    Induction.Control dk T := by
  constructor
  · let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
    exact fun x ↦ (h x).stronglyMeasurable
  intro p hp
  have := frechet_baire E
  let r := fun k ↦ p.comp (T k).toLinearMap
  have hb : BddAbove (Set.range r) := by
    rw [Seminorm.bddAbove_range_iff]
    exact fun x ↦ (isCompact_range (hp.comp (h x))).bddAbove
  refine ⟨fun _ ↦ 1, ⨆ k, r k, integrable_const _, ?_, fun _ ↦ zero_le_one, ?_⟩
  · rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup r (fun k ↦ hp.comp (T k).continuous) hb
  intro k x
  rw [one_mul]
  exact (le_ciSup hb k) x

variable [T2Space E] {κ : K → ℂ} {T : K → E →L[ℂ] E}

theorem compact_average (hc : Continuous κ) (h : ∀ x, Continuous fun k ↦ T k x) :
    ∃ A : E →L[ℂ] E, ∀ x, Represents dk (fun k ↦ κ k • T k x) (A x) := by
  have ha := compact_control dk (T := fun k ↦ κ k • T k) (fun x ↦ hc.smul (h x))
  exact ⟨ha.average, ha.represents⟩

theorem compact_average_finite {H : Type*} [Group H] [Group K] {i : K → H}
    {π : H → E →L[ℂ] E} (hc : Continuous κ) (hf : QuotientDual.FiniteKernel κ)
    (h : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x) (adm : QuotientDual.Admissible dk i π) :
    ∃ A : E →L[ℂ] E, FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      ∀ x, Represents dk (fun k ↦ κ k • π (i k)⁻¹ x) (A x) := by
  obtain ⟨A, ha⟩ := compact_average dk (T := fun k ↦ π (i k)⁻¹) hc h
  obtain ⟨S, hs, hS⟩ := adm κ hc hf
  refine ⟨A, Submodule.finiteDimensional_of_le (S₂ := S) ?_, ha⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, he⟩ := hS x
  have hh : A x = y := (ha x).unique fun L ↦ ⟨(ha x L).1, by
    simpa only [map_smul, smul_eq_mul] using he L⟩
  exact hh.symm ▸ hy

end Compact
end BMSZ.Howe
