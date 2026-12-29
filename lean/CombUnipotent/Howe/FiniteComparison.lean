import CombUnipotent.Howe.OrbitControl
import CombUnipotent.Howe.Average

/-!
# Comparison on finite compact averages

For a fixed finite compact kernel, a seminorm on the image of the
average is bounded by the original continuous orbit norm before averaging.
The constants may depend on the kernel.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Frechet Analysis.QuotientDual MeasureTheory

section Finite

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

theorem finite_bound (i : F →ₗ[ℂ] E) (hi : Function.Injective i)
    (p q : Seminorm ℂ E) (hp : ∀ x, p x = 0 → x = 0) (hq : Continuous q) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, q (i x) ≤ D * p (i x) := by
  let r := p.comp i
  let : Norm F := ⟨r⟩
  have h : NormedSpace.Core ℂ F :=
    { norm_nonneg := apply_nonneg r
      norm_smul := map_smul_eq_mul r
      norm_triangle := map_add_le_add r
      norm_eq_zero_iff := fun x ↦ ⟨fun e ↦ hi ((hp (i x) e).trans (map_zero i).symm),
        fun e ↦ e.symm ▸ map_zero r⟩ }
  let := NormedAddCommGroup.ofCore h
  let := NormedSpace.ofCore h
  exact (q.comp i).bound_of_continuous_normedSpace (hq.comp i.continuous_of_finiteDimensional)

end Finite

variable {G K E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {i : K → G}

omit [Group K] [SecondCountableTopology K] [FirstCountableTopology E] [CompleteSpace E] in
theorem average_bound (a : Controlled π) (hi : Continuous i)
    {κ : K → ℂ} (hc : Continuous κ) {A : E →L[ℂ] E}
    (ha : ∀ x, Represents dk (fun k ↦ κ k • π (i k)⁻¹ x) (A x)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, a.p (A x) ≤ D * a.p x := by
  let c (k : K) := ‖κ k‖ * a.cost (i k)⁻¹
  have h : Continuous c := hc.norm.mul (a.continuous.comp hi.inv)
  refine ⟨∫ k, c k ∂dk, integral_nonneg (fun k ↦ mul_nonneg (norm_nonneg _) (a.pos _).le), ?_⟩
  intro x
  obtain ⟨L, hL, he⟩ := norming a.cont (A x)
  rw [← he, (ha x L).2, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (.of_forall fun k ↦ ?_)
  apply (hL _).trans
  rw [map_smul_eq_mul, show c k = ‖κ k‖ * a.cost (i k)⁻¹ from rfl, mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.bound _ _) (norm_nonneg _)

theorem finite_average_bound [T2Space E] (a b : Controlled π) (hp : ∀ x, a.p x = 0 → x = 0)
    (hi : Continuous i) (h : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x)
    (adm : Admissible dk i (fun g ↦ π g)) {κ : K → ℂ} (hc : Continuous κ)
    (hf : FiniteKernel κ) :
    ∃ (A : E →L[ℂ] E) (D : ℝ), 0 ≤ D ∧ (∀ x, b.p (A x) ≤ D * a.p x) ∧
      ∀ x, Represents dk (fun k ↦ κ k • π (i k)⁻¹ x) (A x) := by
  obtain ⟨A, hA, he⟩ := compact_average_finite dk hc hf h adm
  obtain ⟨C, hC, hc'⟩ := finite_bound _ (LinearMap.range A.toLinearMap).subtype_injective
    a.p b.p hp b.cont
  obtain ⟨D, hD, hd'⟩ := average_bound dk a hi hc he
  refine ⟨A, C * D, mul_nonneg hC.le hD, fun x ↦ ?_, he⟩
  rw [mul_assoc]
  exact (hc' ⟨A x, x, rfl⟩).trans (mul_le_mul_of_nonneg_left (hd' x) hC.le)

end BMSZ.Howe.Scale
