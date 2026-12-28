import CombUnipotent.Theory.WavefrontBoundaryShell

/-! # Contraction with a fixed orbit coordinate -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ENNReal

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {A : N ≃L[ℝ] N} {r R : ℝ}

variable {T : Type} {B : Set T} {Ψ : T × N → E} {f : E → E} {O : Set E}

omit [TopologicalSpace E] [MeasurableSpace E] in
theorem tube_stable (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    (he : ∀ u ∈ B, ∀ v ∈ Metric.closedBall (0 : N) R, f (Ψ (u,v)) = Ψ (u,A v)) :
    Set.MapsTo f (Ψ '' (B ×ˢ Metric.closedBall 0 R)) (Ψ '' (B ×ˢ Metric.closedBall 0 R)) := by
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  exact ⟨(u,A v),⟨hu,normalBall_stable hr hA hv⟩,(he u hu v hv).symm⟩

omit [TopologicalSpace E] [MeasurableSpace E] in
theorem tube_iterate (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    (he : ∀ u ∈ B, ∀ v ∈ Metric.closedBall (0 : N) R, f (Ψ (u,v)) = Ψ (u,A v))
    {u : T} (hu : u ∈ B) {v : N} (hv : v ∈ Metric.closedBall 0 R) (n : ℕ) :
    f^[n] (Ψ (u,v)) = Ψ (u,A^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' A,ih]
    exact he _ hu _ ((normalBall_stable hr hA).iterate n hv)

omit [TopologicalSpace E] [MeasurableSpace E] in
theorem tube_cover (hr₀ : 0 ≤ r) (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    (he : ∀ u ∈ B, ∀ v ∈ Metric.closedBall (0 : N) R, f (Ψ (u,v)) = Ψ (u,A v))
    (h₀ : ∀ u ∈ B, Ψ (u,0) ∉ O) :
    (Ψ '' (B ×ˢ Metric.closedBall 0 R)) ∩ O ⊆ ⋃ n : ℕ, f^[n] '' (Ψ '' (B ×ˢ normalShell A R)) := by
  rintro _ ⟨⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,ho⟩
  have hn : v ≠ 0 := fun h ↦ h₀ u hu (h ▸ ho)
  obtain ⟨n,w,hw,hw'⟩ := Set.mem_iUnion.mp (normalShell_cover hr₀ hr hA hv hn)
  refine Set.mem_iUnion.mpr ⟨n,_,⟨(u,w),⟨hu,hw⟩,rfl⟩,?_⟩
  rw [tube_iterate hr hA he hu hw.1,hw']

end BMSZ.Theory.WavefrontRow.Incidence.Germs
