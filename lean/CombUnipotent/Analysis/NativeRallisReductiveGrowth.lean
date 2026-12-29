import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite covers of length balls and summable shell estimates -/

namespace BMSZ.Analysis.OpenCell.Reductive
open MeasureTheory Filter Topology
open scoped Classical ENNReal

theorem length_cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : G → ℝ)
    (hc : Continuous l) (h1 : l 1 = 0) (h2 : IsCompact {x : G | l x ≤ 2}) :
    ∃ s : Finset G, ∀ x, l x ≤ 2 → ∃ a ∈ s, l (x * a⁻¹) < 1 := by
  let U : G → Set G := fun a => {x | l (x * a⁻¹) < 1}
  have hopen : ∀ a, IsOpen (U a) := by
    intro a
    exact isOpen_lt (hc.comp (continuous_id.mul continuous_const)) continuous_const
  have hcover : {x : G | l x ≤ 2} ⊆ ⋃ a, U a := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨x, ?_⟩
    change l (x * x⁻¹) < 1
    rw [mul_inv_cancel, h1]
    exact zero_lt_one
  obtain ⟨s, hs⟩ := h2.elim_finite_subcover U hopen hcover
  refine ⟨s, ?_⟩
  intro x hx
  have hxs := hs hx
  obtain ⟨a, hxa'⟩ := Set.mem_iUnion.mp hxs
  obtain ⟨ha, hxa⟩ := Set.mem_iUnion.mp hxa'
  exact ⟨a, ha, hxa⟩

theorem length_step {G : Type} [Group G] (l : G → ℝ) (htri : ∀ x y, l (x * y) ≤ l x + l y)
    (hs : ∀ x (r : ℝ), 0 ≤ r → l x ≤ r + 2 → ∃ y z, x = y * z ∧ l y ≤ r ∧ l z ≤ 2) (s : Finset G)
    (ha : ∀ x, l x ≤ 2 → ∃ a ∈ s, l (x * a⁻¹) < 1) (r : ℝ) (hr : 0 ≤ r) :
  {x : G | l x ≤ r + 2} ⊆ ⋃ a ∈ s, (fun x : G ↦ x * a⁻¹) ⁻¹' {x | l x ≤ r + 1} := by
  intro x hx
  obtain ⟨y, z, rfl, hy, hz⟩ := hs x r hr hx
  obtain ⟨a, ha_mem, hza⟩ := ha z hz
  refine Set.mem_iUnion.mpr ⟨a, ?_⟩
  refine Set.mem_iUnion.mpr ⟨ha_mem, ?_⟩
  change l (y * z * a⁻¹) ≤ r + 1
  rw [mul_assoc]
  exact (htri _ _).trans (add_le_add hy hza.le)

theorem volume_cover {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] (s : Finset G) (A B : Set G)
    (h : B ⊆ ⋃ a ∈ s, (fun x : G ↦ x * a⁻¹) ⁻¹' A)
    (hf : μ (⋃ a ∈ s, (fun x : G ↦ x * a⁻¹) ⁻¹' A) ≠ ∞) :
  μ.real B ≤ (s.card : ℝ) * μ.real A := by
  refine (measureReal_mono h hf).trans ((measureReal_biUnion_finset_le (μ := μ) s
    (fun a ↦ (fun x : G ↦ x * a⁻¹) ⁻¹' A)).trans ?_)
  simp [Measure.real, measure_preimage_mul_right, Finset.sum_const, nsmul_eq_mul]

theorem volume_iteration (u : ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (h : ∀ n, u (n + 1) ≤ c * u n) (n : ℕ) :
  u n ≤ c^n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      apply (h n).trans
      refine (mul_le_mul_of_nonneg_left ih hc).trans_eq ?_
      rw [pow_succ', mul_assoc]

theorem length_shells {G : Type} (l : G → ℝ) (hl : ∀ x, 0 ≤ l x) :
  (⋃ n : ℕ, {x : G | (n : ℝ) ≤ l x ∧ l x ≤ n + 1}) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨⌊l x⌋₊, ?_⟩
  exact ⟨Nat.floor_le (hl x), (Nat.lt_floor_add_one (l x)).le⟩

theorem shell_integral {G : Type} [MeasurableSpace G] (μ : Measure G) (s : Set G)
    (hs : MeasurableSet s) (hμ : μ s ≠ ∞) (f : G → ℝ)
    (h : IntegrableOn f s μ) (C : ℝ)
    (hc : ∀ x ∈ s, ‖f x‖ ≤ C) :
  (∫ x in s, ‖f x‖ ∂μ) ≤ μ.real s * C := by
  have hi : IntegrableOn (fun _ : G ↦ C) s μ := integrableOn_const hμ
  exact (setIntegral_mono_on h.norm hi hs hc).trans_eq (by rw [setIntegral_const, smul_eq_mul])

theorem shell_decay {t : ℝ} {n : ℕ} (h : (n : ℝ) ≤ t) (m : ℕ) :
  ‖(Real.exp t ^ m)⁻¹‖ ≤ ((Real.exp 1 ^ m)⁻¹)^n := by
  rw [Real.norm_of_nonneg (by positivity), inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← Real.exp_natCast_mul, mul_one]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) m

theorem volume_summable (c v : ℝ) (hc : 0 ≤ c) :
  ∃ m : ℕ, Summable (fun n : ℕ ↦ (c^n * v) * ((Real.exp 1 ^ m)⁻¹)^n) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c (show 1 < Real.exp 1 from Real.one_lt_exp_iff.mpr zero_lt_one)
  have hden : 0 < Real.exp 1 ^ m := pow_pos (Real.exp_pos 1) m
  have hr0 : 0 ≤ c * (Real.exp 1 ^ m)⁻¹ := mul_nonneg hc (le_of_lt (inv_pos.mpr hden))
  have hr1 : c * (Real.exp 1 ^ m)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hden]
    exact hm
  refine ⟨m, ?_⟩
  have hsum : Summable (fun n : ℕ ↦ (c * (Real.exp 1 ^ m)⁻¹) ^ n * v) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right v
  apply hsum.congr
  intro n
  rw [mul_pow]
  ring

end BMSZ.Analysis.OpenCell.Reductive
