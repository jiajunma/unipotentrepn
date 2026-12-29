import CombUnipotent.Analysis.NativeRallisDilationGrade

/-! # Lifting a smooth vector by summing the successive corrections -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [T2Space W]

/-- At each scale the cost is at most exponential. The rate may depend on
the seminorm. The map into the ambient space also allows single summands. -/
structure Lifts (L : X →L[ℂ] W) (j : V →L[ℂ] W) (Q : ℕ → V → V)
    (b : ℕ → V → X) : Prop where
  factors : ∀ n v, L (b n v) = j (v - Q n v)
  grows : ∀ p : Seminorm ℂ X, Continuous p → ∃ A r : ℝ, 0 ≤ r ∧
    ∀ n v, p (b n v) ≤ A * (r^n * ‖v‖)

variable {L : X →L[ℂ] W} {j : V →L[ℂ] W} {Q : ℕ → V → V} {b : ℕ → V → X}
  {M : ℕ → V → ℝ → Prop} {c : ℝ} {x : V}
  (h : Estimates Q M c) (hx : ∀ m, ∃ a, M m x a) (hb : Lifts L j Q b)
include hb

omit [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
    [T2Space W] in
theorem corrections (x : V) (n : ℕ) :
    L (psum (fun i ↦ b i (rest Q x i)) n) = j (x - rest Q x n) := by
  induction n with
  | zero => simp [psum,rest]
  | succ n ih =>
    rw [psum,Finset.sum_range_succ,map_add,hb.factors]
    rw [psum] at ih
    rw [ih,← map_add,sub_add_sub_cancel]
    rfl

include h hx in
theorem lift : ∃ u, L u = j x := by
  let y := fun n ↦ b n (rest Q x n)
  have hy (p : Seminorm ℂ X) (hp : Continuous p) : Summable (p ∘ y) := by
    obtain ⟨A,r,hr,ha⟩ := hb.grows p hp
    exact Summable.of_nonneg_of_le (fun n ↦ apply_nonneg p (y n))
      (fun n ↦ ha n (rest Q x n)) ((rapid h hx r hr).mul_left A)
  obtain ⟨u,hu⟩ := convergent y hy
  have hz : Tendsto (rest Q x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using (rapid h hx 1 zero_le_one).tendsto_atTop_zero
  have hv : Tendsto (fun n ↦ x - rest Q x n) atTop (𝓝 x) := by
    simpa using hz.const_sub x
  exact ⟨u,tendsto_nhds_unique ((L.continuous.tendsto _).comp hu)
    (((j.continuous.tendsto _).comp hv).congr'
      (Eventually.of_forall fun n ↦ (corrections hb x n).symm))⟩

end BMSZ.Analysis.StarExact.Dilation
